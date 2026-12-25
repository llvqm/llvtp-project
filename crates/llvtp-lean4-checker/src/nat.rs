//! Natural numbers of any size, for literals and built-in arithmetic.

use std::cmp::Ordering;

/// Little-endian limbs without leading zeros, so equal numbers are equal values.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub(crate) struct Nat(Vec<u64>);

const CHUNK_DIGITS: usize = 19;
const CHUNK: u64 = 10_u64.pow(CHUNK_DIGITS as u32);
/// Operands with fewer limbs are multiplied digit by digit.
const KARATSUBA: usize = 40;

fn low(value: u128) -> u64 {
    value as u64
}

fn high(value: u128) -> u64 {
    (value >> 64) as u64
}

impl From<u64> for Nat {
    fn from(value: u64) -> Self {
        Self::normal(vec![value])
    }
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.0.len().cmp(&other.0.len()))
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Nat {
    fn normal(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self(limbs)
    }

    /// The value, if it fits.
    pub fn small(&self) -> Option<u64> {
        match self.0[..] {
            [] => Some(0),
            [value] => Some(value),
            _ => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// Size in 64-bit limbs.
    pub fn limbs(&self) -> usize {
        self.0.len()
    }

    /// Number of binary digits.
    pub fn bits(&self) -> u64 {
        self.0.last().map_or(0, |top| self.0.len() as u64 * 64 - u64::from(top.leading_zeros()))
    }

    /// Reads decimal digits. The caller checks that there is nothing else.
    pub fn from_decimal(digits: &str) -> Self {
        let mut limbs: Vec<u64> = Vec::with_capacity(digits.len() / CHUNK_DIGITS + 1);
        let bytes = digits.as_bytes();
        let first = bytes.len() % CHUNK_DIGITS;
        let chunks = std::iter::once(&bytes[..first]).chain(bytes[first..].chunks(CHUNK_DIGITS));
        for chunk in chunks {
            let mut carry =
                chunk.iter().fold(0, |value: u64, digit| value * 10 + u64::from(digit - b'0'));
            for limb in &mut limbs {
                let value = u128::from(*limb) * u128::from(CHUNK) + u128::from(carry);
                (*limb, carry) = (low(value), high(value));
            }
            if carry != 0 {
                limbs.push(carry);
            }
        }
        Self::normal(limbs)
    }

    /// The time grows with the square of the size, so `charge` is told about every
    /// part of the work, in operations on limbs, and can put an end to it.
    pub fn to_decimal<E>(
        &self,
        mut charge: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<String, E> {
        let mut chunks = Vec::new();
        let mut rest = self.clone();
        while !rest.is_zero() {
            charge(rest.limbs())?;
            chunks.push(rest.divide_by_limb(CHUNK));
        }
        let mut out = chunks.pop().unwrap_or(0).to_string();
        for chunk in chunks.iter().rev() {
            out.push_str(&format!("{chunk:0width$}", width = CHUNK_DIGITS));
        }
        Ok(out)
    }

    /// Divides in place and returns the remainder.
    fn divide_by_limb(&mut self, divisor: u64) -> u64 {
        let mut rest = 0;
        for limb in self.0.iter_mut().rev() {
            let value = u128::from(rest) << 64 | u128::from(*limb);
            *limb = low(value / u128::from(divisor));
            rest = low(value % u128::from(divisor));
        }
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        rest
    }

    pub fn add(&self, other: &Self) -> Self {
        let (long, short) =
            if self.0.len() < other.0.len() { (other, self) } else { (self, other) };
        let mut limbs = long.0.clone();
        if add_to(&mut limbs, &short.0) {
            limbs.push(1);
        }
        Self(limbs)
    }

    /// Zero if `other` is larger.
    pub fn sub(&self, other: &Self) -> Self {
        if *self <= *other {
            return Self::default();
        }
        let mut limbs = self.0.clone();
        subtract_from(&mut limbs, &other.0);
        Self::normal(limbs)
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self::normal(multiply(&self.0, &other.0))
    }

    /// Quotient and remainder. As in Lean, dividing by zero gives zero and
    /// leaves the number as the remainder.
    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        if divisor.is_zero() || self < divisor {
            return (Self::default(), self.clone());
        }
        if let [divisor] = divisor.0[..] {
            let mut quotient = self.clone();
            let rest = quotient.divide_by_limb(divisor);
            return (quotient, Self::from(rest));
        }
        // Knuth's algorithm D: the top bit of the divisor is set, so estimating a
        // digit from the leading limbs is off by at most two.
        let shift = divisor.0[divisor.0.len() - 1].leading_zeros() as usize;
        let divisor = divisor.shl(shift).0;
        let mut rest = self.shl(shift).0;
        let size = divisor.len();
        rest.resize(self.0.len() + 1, 0);
        let (top, next) = (u128::from(divisor[size - 1]), u128::from(divisor[size - 2]));
        let mut quotient = vec![0; rest.len() - size];
        for at in (0..quotient.len()).rev() {
            let leading = u128::from(rest[at + size]) << 64 | u128::from(rest[at + size - 1]);
            let (mut digit, mut left) = if rest[at + size] == divisor[size - 1] {
                (u128::from(u64::MAX), u128::from(rest[at + size - 1]) + top)
            } else {
                (leading / top, leading % top)
            };
            while high(left) == 0 && digit * next > (left << 64 | u128::from(rest[at + size - 2])) {
                digit -= 1;
                left += top;
            }
            let part = &mut rest[at..=at + size];
            let mut borrow = 0;
            for (limb, &factor) in part.iter_mut().zip(&divisor) {
                let product = digit * u128::from(factor) + u128::from(borrow);
                let (value, under) = limb.overflowing_sub(low(product));
                *limb = value;
                borrow = high(product) + u64::from(under);
            }
            let (value, under) = part[size].overflowing_sub(borrow);
            part[size] = value;
            if under {
                digit -= 1;
                let carry = add_to(&mut part[..size], &divisor);
                part[size] = part[size].wrapping_add(u64::from(carry));
            }
            quotient[at] = low(digit);
        }
        (Self::normal(quotient), Self::normal(rest).shr(shift))
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let (mut left, mut right) = (self.clone(), other.clone());
        while !right.is_zero() {
            let rest = left.div_rem(&right).1;
            left = std::mem::replace(&mut right, rest);
        }
        left
    }

    /// The power, unless it could have more limbs than this. That is found out
    /// before anything large is made.
    pub fn pow_within(&self, exponent: u64, limbs: usize) -> Option<Self> {
        if self.bits() <= 1 {
            // Powers of zero and one do not grow.
            return Some(if exponent == 0 { Self::from(1) } else { self.clone() });
        }
        (self.bits().saturating_mul(exponent) <= 64 * limbs as u64).then(|| self.pow(exponent))
    }

    /// The shifted number, unless it has more limbs than this.
    pub fn shl_within(&self, bits: u64, limbs: usize) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::default());
        }
        (self.bits().saturating_add(bits) <= 64 * limbs as u64).then(|| self.shl(bits as usize))
    }

    fn pow(&self, mut exponent: u64) -> Self {
        let (mut result, mut square) = (Self::from(1), self.clone());
        loop {
            if exponent & 1 == 1 {
                result = result.mul(&square);
            }
            exponent >>= 1;
            if exponent == 0 {
                return result;
            }
            square = square.mul(&square);
        }
    }

    fn shl(&self, bits: usize) -> Self {
        if self.is_zero() {
            return Self::default();
        }
        let (limbs, bits) = (bits / 64, bits % 64);
        let mut out = vec![0; limbs];
        let mut carry = 0;
        for &limb in &self.0 {
            out.push(limb << bits | carry);
            carry = if bits == 0 { 0 } else { limb >> (64 - bits) };
        }
        out.push(carry);
        Self::normal(out)
    }

    pub fn shr(&self, bits: usize) -> Self {
        let (limbs, bits) = (bits / 64, bits % 64);
        let rest = self.0.get(limbs..).unwrap_or_default();
        let shifted = rest.iter().enumerate().map(|(at, &limb)| {
            let above = rest.get(at + 1).copied().unwrap_or(0);
            limb >> bits | if bits == 0 { 0 } else { above << (64 - bits) }
        });
        Self::normal(shifted.collect())
    }

    pub fn bitwise(&self, other: &Self, operation: impl Fn(u64, u64) -> u64) -> Self {
        let limb = |number: &Self, at: usize| number.0.get(at).copied().unwrap_or(0);
        let size = self.0.len().max(other.0.len());
        Self::normal((0..size).map(|at| operation(limb(self, at), limb(other, at))).collect())
    }
}

/// Adds the shorter number to the longer one and returns whether there is a
/// carry beyond its end.
fn add_to(long: &mut [u64], short: &[u64]) -> bool {
    let mut carry = false;
    for (at, limb) in long.iter_mut().enumerate() {
        if at >= short.len() && !carry {
            return false;
        }
        let (sum, first) = limb.overflowing_add(short.get(at).copied().unwrap_or(0));
        let (sum, second) = sum.overflowing_add(u64::from(carry));
        (*limb, carry) = (sum, first || second);
    }
    carry
}

/// Subtracts a number that is not larger.
fn subtract_from(long: &mut [u64], short: &[u64]) {
    let mut borrow = false;
    for (at, limb) in long.iter_mut().enumerate() {
        if at >= short.len() && !borrow {
            return;
        }
        let (rest, first) = limb.overflowing_sub(short.get(at).copied().unwrap_or(0));
        let (rest, second) = rest.overflowing_sub(u64::from(borrow));
        (*limb, borrow) = (rest, first || second);
    }
    debug_assert!(!borrow, "the subtrahend is larger");
}

/// The product, which may have leading zeros.
fn multiply(left: &[u64], right: &[u64]) -> Vec<u64> {
    let (long, short) = if left.len() < right.len() { (right, left) } else { (left, right) };
    if short.len() < KARATSUBA {
        let mut out = vec![0; long.len() + short.len()];
        for (at, &factor) in short.iter().enumerate() {
            let mut carry = 0;
            for (limb, &other) in out[at..].iter_mut().zip(long) {
                let value =
                    u128::from(factor) * u128::from(other) + u128::from(*limb) + u128::from(carry);
                (*limb, carry) = (low(value), high(value));
            }
            out[at + long.len()] = carry;
        }
        return out;
    }
    let mut out = vec![0; long.len() + short.len() + 1];
    if long.len() >= 2 * short.len() {
        // Pieces of about equal size.
        for (at, piece) in long.chunks(short.len()).enumerate() {
            add_to(&mut out[at * short.len()..], &multiply(piece, short));
        }
        return out;
    }
    // Karatsuba: three products of half the size instead of four.
    let half = long.len().div_ceil(2);
    let ((a, b), (c, d)) = (long.split_at(half), short.split_at(half));
    let (lower, upper) = (multiply(a, c), multiply(b, d));
    let sum = |x: &[u64], y: &[u64]| {
        let mut sum = x.to_vec();
        sum.push(0);
        add_to(&mut sum, y);
        sum
    };
    let mut middle = multiply(&sum(a, b), &sum(c, d));
    subtract_from(&mut middle, &lower);
    subtract_from(&mut middle, &upper);
    let middle = Nat::normal(middle).0;
    add_to(&mut out, &lower);
    add_to(&mut out[half..], &middle);
    add_to(&mut out[2 * half..], Nat::normal(upper).0.as_slice());
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vectors::{Words, each};

    /// Numbers of many sizes, with long runs of zeros and ones in them, which
    /// is where carries and quotient estimates go wrong.
    pub(crate) struct Numbers(pub u64);

    impl Numbers {
        fn word(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            crate::memo::mix(self.0)
        }

        fn next(&mut self, limbs: u64) -> Nat {
            let count = self.word() % (limbs + 1);
            let limb = |this: &mut Self| match this.word() % 5 {
                0 => 0,
                1 => u64::MAX,
                2 => 1 << (this.word() % 64),
                _ => this.word(),
            };
            Nat::normal((0..count).map(|_| limb(self)).collect())
        }
    }

    impl Nat {
        fn digits(&self) -> String {
            self.to_decimal(|_| Ok::<_, ()>(())).unwrap()
        }
    }

    /// The remainder by a prime, computed without the functions under test.
    fn residue(value: &Nat) -> u128 {
        const PRIME: u128 = (1 << 61) - 1;
        value.0.iter().rev().fold(0, |sum, &limb| {
            let sum = (sum << 32 | u128::from(limb >> 32)) % PRIME;
            (sum << 32 | u128::from(limb & 0xffff_ffff)) % PRIME
        })
    }

    fn times(left: u128, right: u128) -> u128 {
        left * right % ((1 << 61) - 1)
    }

    #[test]
    fn arithmetic_is_consistent() {
        let mut numbers = Numbers(1);
        for round in 0..2000 {
            let limbs = if round % 20 == 0 { 200 } else { 6 };
            let (a, b) = (numbers.next(limbs), numbers.next(limbs));
            let product = a.mul(&b);
            assert_eq!(residue(&product), times(residue(&a), residue(&b)));
            assert_eq!(product, b.mul(&a));
            let sum = a.add(&b);
            assert_eq!(residue(&sum), (residue(&a) + residue(&b)) % ((1 << 61) - 1));
            assert_eq!(sum.sub(&b), a);
            assert_eq!(b.sub(&sum.add(&Nat::from(1))), Nat::default());

            let (quotient, rest) = a.div_rem(&b);
            if b.is_zero() {
                assert_eq!((quotient, rest), (Nat::default(), a.clone()));
            } else {
                assert!(rest < b);
                assert_eq!(quotient.mul(&b).add(&rest), a);
            }
            // Dividends that are just below or at a multiple of the divisor.
            let expected = if b.is_zero() { Nat::default() } else { a.clone() };
            assert_eq!(product.div_rem(&b).0, expected);

            let divisor = a.gcd(&b);
            if !divisor.is_zero() {
                let (x, y) = (a.div_rem(&divisor), b.div_rem(&divisor));
                assert!(x.1.is_zero() && y.1.is_zero());
                assert!(x.0.gcd(&y.0) == Nat::from(1));
            }

            let bits = (numbers.word() % 200) as usize;
            let power = Nat::from(2).pow(bits as u64);
            assert_eq!(a.shl(bits), a.mul(&power));
            assert_eq!(a.shr(bits), a.div_rem(&power).0);
            assert_eq!(Nat::from_decimal(&a.digits()), a);

            // x + y = (x xor y) + 2 (x and y) = (x or y) + (x and y)
            let (both, either) = (a.bitwise(&b, |a, b| a & b), a.bitwise(&b, |a, b| a | b));
            assert_eq!(either.add(&both), sum);
            assert_eq!(a.bitwise(&b, |a, b| a ^ b).add(&both.shl(1)), sum);
            assert_eq!(a.cmp(&b), if a == b { Ordering::Equal } else { sum_order(&a, &b) });
        }
    }

    fn sum_order(a: &Nat, b: &Nat) -> Ordering {
        if a.sub(b).is_zero() { Ordering::Less } else { Ordering::Greater }
    }

    #[test]
    fn sizes_are_known_before() {
        let one = Nat::from(1);
        for bits in 0..64 * 3 {
            // One more binary digit than the shift.
            assert_eq!(one.shl_within(bits, 3), Some(one.shl(bits as usize)));
        }
        assert_eq!(one.shl_within(64 * 3 - 1, 3).unwrap().limbs(), 3);
        assert_eq!(one.shl_within(64 * 3, 3), None);
        assert_eq!(Nat::from(3).shl_within(64 * 3 - 2, 3).unwrap().limbs(), 3);
        assert_eq!(Nat::from(3).shl_within(64 * 3 - 1, 3), None);
        assert_eq!(Nat::from(1 << 63).pow_within(3, 3).unwrap().limbs(), 3);
        assert_eq!(Nat::from(1 << 63).pow_within(4, 3), None);
        // These would end the process if they were tried.
        for value in [1, 2, u64::MAX] {
            assert_eq!(Nat::from(value).shl_within(u64::MAX, usize::MAX >> 6), None);
        }
        assert_eq!(Nat::from(2).pow_within(u64::MAX, usize::MAX >> 6), None);
        // Zero and one stay small, whatever is done.
        let zero = Nat::default();
        assert_eq!(zero.shl_within(u64::MAX, 0), Some(zero.clone()));
        assert_eq!(zero.pow_within(u64::MAX, 0), Some(zero.clone()));
        assert_eq!(zero.pow_within(0, 0), Some(one.clone()));
        assert_eq!(one.pow_within(u64::MAX, 0), Some(one.clone()));
    }

    #[test]
    fn small_numbers_are_exact() {
        for (a, b) in [(0, 0), (1, 0), (0, 7), (7, 7), (u64::MAX, u64::MAX), (u64::MAX, 2)] {
            let (x, y) = (Nat::from(a), Nat::from(b));
            let (a, b) = (u128::from(a), u128::from(b));
            assert_eq!(x.add(&y).digits(), (a + b).to_string());
            assert_eq!(x.mul(&y).digits(), (a * b).to_string());
            assert_eq!(x.sub(&y).digits(), a.saturating_sub(b).to_string());
            let (quotient, rest) = x.div_rem(&y);
            assert_eq!(quotient.digits(), a.checked_div(b).unwrap_or(0).to_string());
            assert_eq!(rest.digits(), a.checked_rem(b).unwrap_or(a).to_string());
        }
        assert_eq!(Nat::from(3).pow(0), Nat::from(1));
        assert_eq!(Nat::default().pow(0), Nat::from(1));
        assert_eq!(Nat::from(10).pow(40).digits(), format!("1{}", "0".repeat(40)));
        assert_eq!((Nat::from(8).bits(), Nat::default().bits()), (4, 0));
    }

    fn read(words: &mut Words<'_>) -> Nat {
        let digits = words.next().expect("a number");
        assert!(digits.is_ascii());
        let limbs = digits.as_bytes().rchunks(16).map(|limb| {
            u64::from_str_radix(std::str::from_utf8(limb).unwrap(), 16).expect("digits")
        });
        Nat::normal(limbs.collect())
    }

    #[test]
    fn arithmetic_agrees_with_the_verified_model() {
        each("numbers.txt", |function, question, answer| {
            if function == "decimal" {
                assert_eq!(Nat::from_decimal(question.next().unwrap()), read(answer));
                return;
            }
            let left = read(question);
            if let "shl" | "shr" | "pow" = function {
                let count: usize = question.next().unwrap().parse().unwrap();
                let found = match function {
                    "shl" => left.shl(count),
                    "shr" => left.shr(count),
                    _ => left.pow(count as u64),
                };
                assert_eq!(found, read(answer), "{function} {left:x?} {count}");
                return;
            }
            let right = read(question);
            let found = match function {
                "add" => left.add(&right),
                "sub" => left.sub(&right),
                "mul" => left.mul(&right),
                "div" => left.div_rem(&right).0,
                "rem" => left.div_rem(&right).1,
                "gcd" => left.gcd(&right),
                "and" => left.bitwise(&right, |a, b| a & b),
                "or" => left.bitwise(&right, |a, b| a | b),
                "xor" => left.bitwise(&right, |a, b| a ^ b),
                "cmp" => Nat::from((left.cmp(&right) as i8 + 1) as u64),
                _ => panic!("unknown function {function}"),
            };
            assert_eq!(found, read(answer), "{function} {left:x?} {right:x?}");
        });
    }
}
