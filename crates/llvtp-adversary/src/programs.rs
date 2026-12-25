//! Equations between small programs, with a proof by reflexivity.
//!
//! The programs are evaluated here, without any checker. If the two sides have
//! different values for some values of their variables, the equation is wrong,
//! and a checker that accepts it is broken. The two sides are made from the same
//! program, so that they often differ in one place only.

use std::rc::Rc;

use crate::random::Random;
use crate::source::{Binder, Draft, Expr, Id, Level};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Type {
    Nat,
    Bool,
    /// Two numbers.
    Pair,
    /// Numbers.
    List,
    /// From numbers to numbers.
    Function,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Gcd,
    And,
    Or,
    Xor,
    Left,
    Right,
}

const OPS: [(Op, &str); 12] = [
    (Op::Add, "Nat.add"),
    (Op::Sub, "Nat.sub"),
    (Op::Mul, "Nat.mul"),
    (Op::Div, "Nat.div"),
    (Op::Mod, "Nat.mod"),
    (Op::Pow, "Nat.pow"),
    (Op::Gcd, "Nat.gcd"),
    (Op::And, "Nat.land"),
    (Op::Or, "Nat.lor"),
    (Op::Xor, "Nat.xor"),
    (Op::Left, "Nat.shiftLeft"),
    (Op::Right, "Nat.shiftRight"),
];

/// Other constants that programs and equations between them can have. Which ones a case
/// has depends on the case.
const CONSTANTS: [&str; 19] = [
    "Nat",
    "Nat.succ",
    "Nat.rec",
    "Nat.beq",
    "Nat.ble",
    "Bool",
    "Bool.true",
    "Bool.false",
    "Bool.not",
    "Bool.rec",
    "Prod",
    "Prod.mk",
    "Prod.rec",
    "List",
    "List.nil",
    "List.cons",
    "List.rec",
    "Eq",
    "Eq.refl",
];

/// These are only used if the source has them.
const OPTIONAL: [&str; 2] = ["Prod.fst", "Prod.snd"];

/// All constants that a source needs.
pub fn needed() -> impl Iterator<Item = &'static str> {
    OPS.into_iter().map(|(_, path)| path).chain(CONSTANTS)
}

type Var = u32;

/// Every binder has a variable of its own.
#[derive(Debug, Clone, PartialEq)]
enum Term {
    Var(Var, Type),
    Number(u128),
    Succ(Box<Term>),
    Op(Op, Box<Term>, Box<Term>),
    /// `Nat.rec`: the number, the start, and a step with predecessor and result.
    Repeat(Box<Term>, Box<Term>, Var, Var, Box<Term>),
    Apply(Box<Term>, Box<Term>),
    First(Box<Term>, Style),
    Second(Box<Term>, Style),
    /// `List.rec`: the list, the start, and a step with head, tail and result.
    Fold(Box<Term>, Box<Term>, [Var; 3], Box<Term>),
    Truth(bool),
    Same(Box<Term>, Box<Term>),
    Most(Box<Term>, Box<Term>),
    Not(Box<Term>),
    Pair(Box<Term>, Box<Term>),
    Empty,
    Cons(Box<Term>, Box<Term>),
    Function(Var, Box<Term>),
    /// `Bool.rec`: the condition, and what holds if it is true or false.
    If(Type, Box<Term>, Box<Term>, Box<Term>),
    /// A local definition, as `let` or as a function that is applied.
    Local(Type, Var, Box<Term>, Box<Term>, bool),
}

/// Ways to take a part of a pair.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Projection,
    Constant,
    Recursor,
}

use Term as T;

#[derive(Clone)]
enum Value<'a> {
    Number(u128),
    Truth(bool),
    Pair(u128, u128),
    List(Vec<u128>),
    Closure(Rc<Scope<'a>>, Var, &'a Term),
    /// The function that adds the square of its argument to a number.
    Given(u128),
}

struct Scope<'a> {
    var: Var,
    value: Value<'a>,
    outer: Option<Rc<Scope<'a>>>,
}

type Env<'a> = Option<Rc<Scope<'a>>>;

fn bind<'a>(env: &Env<'a>, var: Var, value: Value<'a>) -> Env<'a> {
    Some(Rc::new(Scope { var, value, outer: env.clone() }))
}

fn power(base: u128, exponent: u128) -> Option<u128> {
    base.checked_pow(u32::try_from(exponent).ok()?)
}

fn compute(op: Op, a: u128, b: u128) -> Option<u128> {
    Some(match op {
        Op::Add => a.checked_add(b)?,
        Op::Sub => a.saturating_sub(b),
        Op::Mul => a.checked_mul(b)?,
        Op::Div => a.checked_div(b).unwrap_or(0),
        Op::Mod => a.checked_rem(b).unwrap_or(a),
        Op::Pow => power(a, b)?,
        Op::Gcd => {
            let (mut a, mut b) = (a, b);
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        }
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Left => a.checked_mul(power(2, b)?)?,
        Op::Right => u32::try_from(b).ok().and_then(|b| a.checked_shr(b)).unwrap_or(0),
    })
}

/// Evaluates a term. There is no answer if a number gets too large or if it
/// takes too long.
fn value<'a>(term: &'a Term, env: &Env<'a>, fuel: &mut u32) -> Option<Value<'a>> {
    *fuel = fuel.checked_sub(1)?;
    let number = |term: &'a Term, env: &Env<'a>, fuel: &mut u32| match value(term, env, fuel)? {
        Value::Number(number) => Some(number),
        _ => unreachable!("the term is a number"),
    };
    Some(match term {
        T::Var(var, _) => {
            let mut scope = env.as_ref();
            while scope.is_some_and(|scope| scope.var != *var) {
                scope = scope.and_then(|scope| scope.outer.as_ref());
            }
            scope.expect("the variable has a value").value.clone()
        }
        T::Number(number) => Value::Number(*number),
        T::Succ(a) => Value::Number(number(a, env, fuel)?.checked_add(1)?),
        T::Op(op, a, b) => {
            Value::Number(compute(*op, number(a, env, fuel)?, number(b, env, fuel)?)?)
        }
        T::Repeat(count, start, before, result, step) => {
            let mut now = value(start, env, fuel)?;
            for index in 0..number(count, env, fuel)? {
                let env = bind(&bind(env, *before, Value::Number(index)), *result, now);
                now = value(step, &env, fuel)?;
            }
            now
        }
        T::Apply(f, x) => {
            let x = number(x, env, fuel)?;
            match value(f, env, fuel)? {
                Value::Closure(env, var, body) => {
                    value(body, &bind(&Some(env), var, Value::Number(x)), fuel)?
                }
                Value::Given(add) => Value::Number(x.checked_mul(x)?.checked_add(add)?),
                _ => unreachable!("the term is a function"),
            }
        }
        T::First(pair, _) | T::Second(pair, _) => {
            let Value::Pair(a, b) = value(pair, env, fuel)? else {
                unreachable!("the term is a pair")
            };
            Value::Number(if matches!(term, T::First(..)) { a } else { b })
        }
        T::Fold(items, start, [head, tail, result], step) => {
            let Value::List(items) = value(items, env, fuel)? else {
                unreachable!("the term is a list")
            };
            let mut now = value(start, env, fuel)?;
            for (at, item) in items.iter().enumerate().rev() {
                let rest = items[at + 1..].to_vec();
                let env = bind(env, *head, Value::Number(*item));
                let env = bind(&bind(&env, *tail, Value::List(rest)), *result, now);
                now = value(step, &env, fuel)?;
            }
            now
        }
        T::Truth(truth) => Value::Truth(*truth),
        T::Same(a, b) => Value::Truth(number(a, env, fuel)? == number(b, env, fuel)?),
        T::Most(a, b) => Value::Truth(number(a, env, fuel)? <= number(b, env, fuel)?),
        T::Not(a) => match value(a, env, fuel)? {
            Value::Truth(truth) => Value::Truth(!truth),
            _ => unreachable!("the term is a truth value"),
        },
        T::Pair(a, b) => Value::Pair(number(a, env, fuel)?, number(b, env, fuel)?),
        T::Empty => Value::List(vec![]),
        T::Cons(head, tail) => match value(tail, env, fuel)? {
            Value::List(mut items) => {
                items.insert(0, number(head, env, fuel)?);
                Value::List(items)
            }
            _ => unreachable!("the term is a list"),
        },
        T::Function(var, body) => {
            // The scope that a closure keeps must exist.
            let env = env.clone().or_else(|| bind(&None, Var::MAX, Value::Truth(true)))?;
            Value::Closure(env, *var, body)
        }
        T::If(_, condition, yes, no) => match value(condition, env, fuel)? {
            Value::Truth(truth) => value(if truth { yes } else { no }, env, fuel)?,
            _ => unreachable!("the term is a truth value"),
        },
        T::Local(_, var, meaning, body, _) => {
            let meaning = value(meaning, env, fuel)?;
            value(body, &bind(env, *var, meaning), fuel)?
        }
    })
}

/// Whether two values differ, as far as can be seen.
fn differ(a: &Value<'_>, b: &Value<'_>) -> bool {
    let apply = |f: &Value<'_>, x: u128| match f {
        Value::Closure(env, var, body) => {
            let env = bind(&Some(env.clone()), *var, Value::Number(x));
            match value(body, &env, &mut 10_000)? {
                Value::Number(number) => Some(number),
                _ => unreachable!("the function gives numbers"),
            }
        }
        Value::Given(add) => x.checked_mul(x)?.checked_add(*add),
        _ => unreachable!("the value is a function"),
    };
    match (a, b) {
        (Value::Number(a), Value::Number(b)) => a != b,
        (Value::Truth(a), Value::Truth(b)) => a != b,
        (Value::Pair(a, b), Value::Pair(c, d)) => (a, b) != (c, d),
        (Value::List(a), Value::List(b)) => a != b,
        _ => [0, 1, 2, 3, 7, 100].iter().any(|x| {
            let (a, b) = (apply(a, *x), apply(b, *x));
            a.is_some() && b.is_some() && a != b
        }),
    }
}

struct Maker<'r> {
    random: &'r mut Random,
    next: Var,
}

impl Maker<'_> {
    fn var(&mut self) -> Var {
        self.next += 1;
        self.next
    }

    fn number(&mut self) -> u128 {
        let random = &mut *self.random;
        let edge = *random.pick(&[1 << 8, 1 << 32, 1 << 63, 1 << 64, 1 << 65, 1 << 100]);
        match random.below(12) {
            0..8 => random.below(8) as u128,
            8 => random.below(1000) as u128,
            9 => edge,
            10 => edge - 1,
            _ => edge + random.below(5) as u128,
        }
    }

    fn some(&mut self, ty: Type, vars: &[(Var, Type)], depth: usize) -> Box<Term> {
        Box::new(self.term(ty, vars, depth))
    }

    fn style(&mut self) -> Style {
        *self.random.pick(&[Style::Projection, Style::Constant, Style::Recursor])
    }

    fn term(&mut self, ty: Type, vars: &[(Var, Type)], depth: usize) -> Term {
        use Type::{Bool, Function, List, Nat, Pair};
        let fitting: Vec<Var> =
            vars.iter().filter(|(_, other)| *other == ty).map(|(var, _)| *var).collect();
        if !fitting.is_empty() && self.random.percent(if depth == 0 { 70 } else { 20 }) {
            return T::Var(*self.random.pick(&fitting), ty);
        }
        if depth == 0 {
            return match ty {
                Nat => T::Number(self.number()),
                Bool => T::Truth(self.random.percent(50)),
                Pair => T::Pair(self.some(Nat, vars, 0), self.some(Nat, vars, 0)),
                List => T::Empty,
                Function => {
                    let var = self.var();
                    T::Function(var, self.some(Nat, &with(vars, &[(var, Nat)]), 0))
                }
            };
        }
        let depth = depth - 1;
        if self.random.percent(8) {
            return T::If(
                ty,
                self.some(Bool, vars, depth),
                self.some(ty, vars, depth),
                self.some(ty, vars, depth),
            );
        }
        if self.random.percent(10) {
            let (var, of) =
                (self.var(), *self.random.pick(&[Nat, Nat, Bool, Pair, List, Function]));
            let meaning = self.some(of, vars, depth);
            let body = self.some(ty, &with(vars, &[(var, of)]), depth);
            return T::Local(of, var, meaning, body, self.random.percent(50));
        }
        match ty {
            Nat => match self.random.below(13) {
                0 => T::Number(self.number()),
                1 => T::Succ(self.some(Nat, vars, depth)),
                2..6 => {
                    let op = self.random.pick(&OPS).0;
                    let a = self.some(Nat, vars, depth);
                    // Large powers are not interesting.
                    let b = if matches!(op, Op::Pow | Op::Left) {
                        Box::new(T::Number(self.random.below(9) as u128))
                    } else {
                        self.some(Nat, vars, depth)
                    };
                    T::Op(op, a, b)
                }
                6 | 7 => {
                    let (before, result) = (self.var(), self.var());
                    let count = if self.random.percent(70) {
                        Box::new(T::Number(self.random.below(5) as u128))
                    } else {
                        self.some(Nat, vars, 0)
                    };
                    let start = self.some(Nat, vars, depth);
                    let inner = with(vars, &[(before, Nat), (result, Nat)]);
                    T::Repeat(count, start, before, result, self.some(Nat, &inner, depth))
                }
                8 | 9 => T::Apply(self.some(Function, vars, depth), self.some(Nat, vars, depth)),
                10 => T::First(self.some(Pair, vars, depth), self.style()),
                11 => T::Second(self.some(Pair, vars, depth), self.style()),
                _ => {
                    let names = [self.var(), self.var(), self.var()];
                    let inner = [(names[0], Nat), (names[1], List), (names[2], Nat)];
                    let items = self.some(List, vars, depth);
                    let start = self.some(Nat, vars, depth);
                    T::Fold(items, start, names, self.some(Nat, &with(vars, &inner), depth))
                }
            },
            Bool => match self.random.below(4) {
                0 => T::Truth(self.random.percent(50)),
                1 => T::Not(self.some(Bool, vars, depth)),
                2 => T::Same(self.some(Nat, vars, depth), self.some(Nat, vars, depth)),
                _ => T::Most(self.some(Nat, vars, depth), self.some(Nat, vars, depth)),
            },
            Pair => T::Pair(self.some(Nat, vars, depth), self.some(Nat, vars, depth)),
            List if self.random.percent(25) => T::Empty,
            List => T::Cons(self.some(Nat, vars, depth), self.some(List, vars, depth)),
            Function => {
                let var = self.var();
                T::Function(var, self.some(Nat, &with(vars, &[(var, Nat)]), depth))
            }
        }
    }

    /// Two programs with the same variables, made from one.
    fn sides(&mut self) -> (Vec<(Var, Type)>, Term, Term) {
        let types = [Type::Nat, Type::Bool, Type::Pair, Type::List, Type::Function];
        let vars: Vec<(Var, Type)> =
            (0..self.random.below(4)).map(|_| (self.var(), *self.random.pick(&types))).collect();
        let ty = types[self.random.weighted(&[60, 15, 10, 10, 5])];
        let depth = 1 + self.random.below(4);
        let left = self.term(ty, &vars, depth);
        let mut right = left.clone();
        for wrong in [false, true, false] {
            for _ in 0..self.random.below(if wrong { 3 } else { 4 }) {
                right = self.change(&right, wrong).unwrap_or(right);
            }
        }
        (vars, left, right)
    }

    /// Whether two programs differ for some values of their variables, or
    /// nothing if they could not be evaluated for most of the values.
    fn compare(&mut self, vars: &[(Var, Type)], left: &Term, right: &Term) -> Option<bool> {
        let (mut known, mut wrong) = (0, false);
        for round in 0..12 {
            let mut env = None;
            for (var, ty) in vars {
                let number = if round == 0 { 0 } else { self.number() };
                let other = self.random.below(5) as u128;
                let value = match ty {
                    Type::Nat => Value::Number(number),
                    Type::Bool => Value::Truth(number % 2 == 0),
                    Type::Pair => Value::Pair(number, other),
                    Type::List => Value::List((0..other).map(|item| item + number % 7).collect()),
                    Type::Function => Value::Given(other),
                };
                env = bind(&env, *var, value);
            }
            let sides = [left, right].map(|side| value(side, &env, &mut 10_000));
            if let [Some(a), Some(b)] = &sides {
                known += 1;
                wrong |= differ(a, b);
            }
        }
        (known >= 6).then_some(wrong)
    }

    /// The same program in other words.
    fn rewrite(&mut self, term: &Term) -> Term {
        let same = Box::new(term.clone());
        let ty = type_of(term);
        if self.random.percent(30) {
            let var = self.var();
            let body = Box::new(T::Var(var, ty));
            return T::Local(ty, var, same, body, self.random.percent(50));
        }
        match (ty, term) {
            (Type::Pair, _) => {
                let (a, b) = (self.style(), self.style());
                T::Pair(Box::new(T::First(same.clone(), a)), Box::new(T::Second(same, b)))
            }
            (Type::Function, _) => {
                let var = self.var();
                T::Function(var, Box::new(T::Apply(same, Box::new(T::Var(var, Type::Nat)))))
            }
            (Type::Bool, _) => T::If(ty, same, Box::new(T::Truth(true)), Box::new(T::Truth(false))),
            (_, T::Number(number)) if *number > 0 => {
                let part = self.random.below(5) as u128;
                match number.checked_sub(part) {
                    Some(rest) if self.random.percent(50) => {
                        T::Op(Op::Add, Box::new(T::Number(rest)), Box::new(T::Number(part)))
                    }
                    _ => T::Succ(Box::new(T::Number(number - 1))),
                }
            }
            (Type::Nat, _) => T::Op(Op::Add, same, Box::new(T::Number(0))),
            _ => T::If(ty, Box::new(T::Truth(true)), same, Box::new(self.term(ty, &[], 0))),
        }
    }

    /// A program that is a little different, if there is an easy way.
    fn disturb(&mut self, term: &Term) -> Option<Term> {
        Some(match term.clone() {
            T::Number(number) if self.random.percent(50) => T::Number(number.checked_add(1)?),
            T::Number(number) => T::Number(number.checked_sub(1)?),
            T::Truth(truth) => T::Truth(!truth),
            T::Succ(a) => *a,
            T::Op(op, a, b) => match self.random.below(3) {
                0 => T::Op(op, b, a),
                1 if !matches!(op, Op::Pow | Op::Left) => {
                    // Not one of the operations that make large numbers.
                    let small = [Op::Add, Op::Sub, Op::Div, Op::Mod, Op::Gcd, Op::And, Op::Xor];
                    T::Op(*self.random.pick(&small), a, b)
                }
                _ => T::Succ(Box::new(term.clone())),
            },
            T::Repeat(count, start, before, result, step) => {
                T::Repeat(Box::new(T::Succ(count)), start, before, result, step)
            }
            T::First(pair, style) => T::Second(pair, style),
            T::Second(pair, style) => T::First(pair, style),
            T::Same(a, b) => T::Most(a, b),
            T::Most(a, b) if self.random.percent(50) => T::Most(b, a),
            T::Most(a, b) => T::Same(a, b),
            T::Not(a) => *a,
            T::Pair(a, b) => T::Pair(b, a),
            T::Empty => T::Cons(Box::new(T::Number(0)), Box::new(T::Empty)),
            T::Cons(head, tail) => match *tail {
                T::Cons(second, tail) => T::Cons(second, Box::new(T::Cons(head, tail))),
                _ => *tail,
            },
            T::If(ty, condition, yes, no) => T::If(ty, condition, no, yes),
            T::Var(_, Type::Nat) => T::Succ(Box::new(term.clone())),
            _ => return None,
        })
    }

    /// Changes one place in a term.
    fn change(&mut self, term: &Term, wrong: bool) -> Option<Term> {
        let mut new = term.clone();
        let mut at = self.random.below(size(term));
        let place = nth(&mut new, &mut at).expect("the place exists");
        *place = if wrong { self.disturb(place)? } else { self.rewrite(place) };
        Some(new)
    }
}

fn with(vars: &[(Var, Type)], more: &[(Var, Type)]) -> Vec<(Var, Type)> {
    [vars, more].concat()
}

fn type_of(term: &Term) -> Type {
    match term {
        T::Var(_, ty) | T::If(ty, ..) => *ty,
        T::Local(_, _, _, body, _) => type_of(body),
        T::Truth(_) | T::Same(..) | T::Most(..) | T::Not(_) => Type::Bool,
        T::Pair(..) => Type::Pair,
        T::Empty | T::Cons(..) => Type::List,
        T::Function(..) => Type::Function,
        _ => Type::Nat,
    }
}

fn parts(term: &mut Term) -> Vec<&mut Term> {
    match term {
        T::Var(..) | T::Number(_) | T::Truth(_) | T::Empty => vec![],
        T::Succ(a) | T::First(a, _) | T::Second(a, _) | T::Not(a) | T::Function(_, a) => vec![a],
        T::Op(_, a, b)
        | T::Apply(a, b)
        | T::Same(a, b)
        | T::Most(a, b)
        | T::Pair(a, b)
        | T::Cons(a, b)
        | T::Local(_, _, a, b, _) => vec![a, b],
        T::Repeat(a, b, _, _, c) | T::Fold(a, b, _, c) | T::If(_, a, b, c) => vec![a, b, c],
    }
}

fn size(term: &Term) -> usize {
    let mut term = term.clone();
    1 + parts(&mut term).iter().map(|part| size(part)).sum::<usize>()
}

fn nth<'t>(term: &'t mut Term, at: &mut usize) -> Option<&'t mut Term> {
    if *at == 0 {
        return Some(term);
    }
    *at -= 1;
    parts(term).into_iter().find_map(|part| nth(part, at))
}

/// Writes programs as terms of Lean.
struct Lean<'d, 'a> {
    draft: &'d mut Draft<'a>,
    /// Variables in scope, the innermost last.
    scope: Vec<Var>,
}

impl Lean<'_, '_> {
    fn constant(&mut self, path: &str, levels: &[usize]) -> Id {
        debug_assert!(needed().chain(OPTIONAL).any(|other| other == path), "{path} is not listed");
        let levels = levels.iter().map(|level| numeral(self.draft, *level)).collect();
        let name = self.draft.source.name(path).expect("`missing` was asked before");
        self.draft.add(Expr::Const(name, levels))
    }

    fn call(&mut self, f: Id, args: &[Id]) -> Id {
        args.iter().fold(f, |f, x| self.draft.add(Expr::App(f, *x)))
    }

    fn binder(&mut self) -> Binder {
        Binder { name: self.draft.add_name("x"), info: "default".into() }
    }

    fn ty(&mut self, ty: Type) -> Id {
        let nat = self.constant("Nat", &[]);
        match ty {
            Type::Nat => nat,
            Type::Bool => self.constant("Bool", &[]),
            Type::Pair => {
                let pair = self.constant("Prod", &[0, 0]);
                self.call(pair, &[nat, nat])
            }
            Type::List => {
                let list = self.constant("List", &[0]);
                self.call(list, &[nat])
            }
            Type::Function => {
                let binder = self.binder();
                self.draft.add(Expr::Pi(binder, nat, nat))
            }
        }
    }

    fn function(&mut self, params: &[(Var, Type)], body: &Term) -> Id {
        let Some(((var, ty), rest)) = params.split_first() else { return self.term(body) };
        let (ty, binder) = (self.ty(*ty), self.binder());
        self.scope.push(*var);
        let body = self.function(rest, body);
        self.scope.pop();
        self.draft.add(Expr::Lam(binder, ty, body))
    }

    /// A function that gives the same type for all arguments of a type.
    fn motive(&mut self, from: Type, to: Type) -> Id {
        let (from, to, binder) = (self.ty(from), self.ty(to), self.binder());
        self.draft.add(Expr::Lam(binder, from, to))
    }

    fn part(&mut self, pair: &Term, style: Style, index: u64) -> Id {
        let (nat, value) = (self.ty(Type::Nat), self.term(pair));
        let known = self.draft.source.name("Prod.fst").is_some();
        match style {
            Style::Projection | Style::Constant if style == Style::Projection || !known => {
                let name = self.draft.add_name("Prod");
                self.draft.add(Expr::Proj(name, index, value))
            }
            Style::Projection | Style::Constant => {
                let path = if index == 0 { "Prod.fst" } else { "Prod.snd" };
                let constant = self.constant(path, &[0, 0]);
                self.call(constant, &[nat, nat, value])
            }
            Style::Recursor => {
                let recursor = self.constant("Prod.rec", &[1, 0, 0]);
                let motive = self.motive(Type::Pair, Type::Nat);
                let (var, inner, outer) =
                    (Expr::Var(1 - index as usize), self.binder(), self.binder());
                let var = self.draft.add(var);
                let body = self.draft.add(Expr::Lam(inner, nat, var));
                let step = self.draft.add(Expr::Lam(outer, nat, body));
                self.call(recursor, &[nat, nat, motive, step, value])
            }
        }
    }

    fn term(&mut self, term: &Term) -> Id {
        use Type::{Bool, List, Nat};
        match term {
            T::Var(var, _) => {
                let index = self.scope.iter().rev().position(|other| other == var);
                self.draft.add(Expr::Var(index.expect("the variable is in scope")))
            }
            T::Number(number) => self.draft.add(Expr::Nat(number.to_string().into())),
            T::Succ(a) => {
                let (succ, a) = (self.constant("Nat.succ", &[]), self.term(a));
                self.call(succ, &[a])
            }
            T::Op(op, a, b) => {
                let path = OPS.iter().find(|(other, _)| other == op).expect("all are listed").1;
                let args = [self.constant(path, &[]), self.term(a), self.term(b)];
                self.call(args[0], &args[1..])
            }
            T::Repeat(count, start, before, result, step) => {
                let recursor = self.constant("Nat.rec", &[1]);
                let motive = self.motive(Nat, Nat);
                let (start, count) = (self.term(start), self.term(count));
                let step = self.function(&[(*before, Nat), (*result, Nat)], step);
                self.call(recursor, &[motive, start, step, count])
            }
            T::Apply(f, x) => {
                let (f, x) = (self.term(f), self.term(x));
                self.call(f, &[x])
            }
            T::First(pair, style) => self.part(pair, *style, 0),
            T::Second(pair, style) => self.part(pair, *style, 1),
            T::Fold(items, start, [head, tail, result], step) => {
                let (nat, recursor) = (self.ty(Nat), self.constant("List.rec", &[1, 0]));
                let motive = self.motive(List, Nat);
                let (items, start) = (self.term(items), self.term(start));
                let step = self.function(&[(*head, Nat), (*tail, List), (*result, Nat)], step);
                self.call(recursor, &[nat, motive, start, step, items])
            }
            T::Truth(truth) => self.constant(if *truth { "Bool.true" } else { "Bool.false" }, &[]),
            T::Same(a, b) | T::Most(a, b) => {
                let path = if matches!(term, T::Same(..)) { "Nat.beq" } else { "Nat.ble" };
                let args = [self.constant(path, &[]), self.term(a), self.term(b)];
                self.call(args[0], &args[1..])
            }
            T::Not(a) => {
                let (not, a) = (self.constant("Bool.not", &[]), self.term(a));
                self.call(not, &[a])
            }
            T::Pair(a, b) => {
                let (nat, make) = (self.ty(Nat), self.constant("Prod.mk", &[0, 0]));
                let (a, b) = (self.term(a), self.term(b));
                self.call(make, &[nat, nat, a, b])
            }
            T::Empty => {
                let (nat, nil) = (self.ty(Nat), self.constant("List.nil", &[0]));
                self.call(nil, &[nat])
            }
            T::Cons(head, tail) => {
                let (nat, cons) = (self.ty(Nat), self.constant("List.cons", &[0]));
                let (head, tail) = (self.term(head), self.term(tail));
                self.call(cons, &[nat, head, tail])
            }
            T::Function(var, body) => self.function(&[(*var, Nat)], body),
            T::If(ty, condition, yes, no) => {
                let recursor = self.constant("Bool.rec", &[1]);
                let motive = self.motive(Bool, *ty);
                let (no, yes, condition) = (self.term(no), self.term(yes), self.term(condition));
                self.call(recursor, &[motive, no, yes, condition])
            }
            T::Local(ty, var, meaning, body, true) => {
                let (of, meaning) = (self.ty(*ty), self.term(meaning));
                self.scope.push(*var);
                let body = self.term(body);
                self.scope.pop();
                let name = self.draft.add_name("x");
                self.draft.add(Expr::Let(name, false, of, meaning, body))
            }
            T::Local(ty, var, meaning, body, false) => {
                let (function, meaning) = (self.function(&[(*var, *ty)], body), self.term(meaning));
                self.call(function, &[meaning])
            }
        }
    }
}

pub fn numeral(draft: &mut Draft<'_>, number: usize) -> Id {
    (0..number).fold(0, |level, _| draft.add_level(Level::Succ(level)))
}

/// Adds a theorem that says that two programs are equal. Returns its number,
/// and whether it is certainly wrong.
pub fn equation(draft: &mut Draft<'_>, random: &mut Random) -> (usize, bool) {
    let mut maker = Maker { random, next: 0 };
    let (vars, left, right, wrong) = loop {
        let (vars, left, right) = maker.sides();
        // Checkers give up on programs that take too long, which says nothing.
        if let Some(wrong) = maker.compare(&vars, &left, &right) {
            break (vars, left, right, wrong);
        }
    };
    let ty = type_of(&left);

    let mut lean = Lean { draft, scope: vars.iter().map(|(var, _)| *var).collect() };
    let of = lean.ty(ty);
    let (a, b) = (lean.term(&left), lean.term(&right));
    let (eq, refl) = (lean.constant("Eq", &[1]), lean.constant("Eq.refl", &[1]));
    let mut statement = lean.call(eq, &[of, a, b]);
    let mut proof = lean.call(refl, &[of, a]);
    for (_, ty) in vars.iter().rev() {
        let (ty, binder) = (lean.ty(*ty), lean.binder());
        statement = lean.draft.add(Expr::Pi(binder.clone(), ty, statement));
        proof = lean.draft.add(Expr::Lam(binder, ty, proof));
    }
    (draft.theorem("claim", statement, proof), wrong)
}
