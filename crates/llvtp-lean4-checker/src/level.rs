//! Universe levels.
//!
//! Comparing levels follows Lean's own procedure step by step, although it does
//! not find every equality that holds. A better one would accept declarations
//! that Lean rejects.

use crate::control::Result;
use crate::store::{Level, LevelNode, Levels, Name, Store};

impl Store<'_> {
    pub fn succ(&mut self, level: Level) -> Level {
        self.level(LevelNode::Succ(level))
    }

    fn succ_times(&mut self, level: Level, count: u32) -> Level {
        (0..count).fold(level, |level, _| self.succ(level))
    }

    /// Splits off all outer successors and counts them.
    fn offset(&self, level: Level) -> (Level, u32) {
        let (mut level, mut count) = (level, 0);
        while let LevelNode::Succ(below) = self.level_node(level) {
            (level, count) = (below, count + 1);
        }
        (level, count)
    }

    /// The number that the level is written as, if it is one.
    fn numeral(&self, level: Level) -> Option<u32> {
        let (base, count) = self.offset(level);
        (base == Level::ZERO).then_some(count)
    }

    /// The larger of two levels, with the simplifications that Lean's kernel
    /// makes whenever it builds one.
    pub fn max(&mut self, left: Level, right: Level) -> Level {
        if let (Some(l), Some(r)) = (self.numeral(left), self.numeral(right)) {
            return if l >= r { left } else { right };
        }
        let contains = |level: Level, part: Level| matches!(self.level_node(level), LevelNode::Max(l, r) if l == part || r == part);
        if left == right || left == Level::ZERO || contains(right, left) {
            right
        } else if right == Level::ZERO || contains(left, right) {
            left
        } else {
            let ((l, l_count), (r, r_count)) = (self.offset(left), self.offset(right));
            if l == r {
                return if l_count > r_count { left } else { right };
            }
            self.level(LevelNode::Max(left, right))
        }
    }

    /// The level of functions between two levels.
    pub fn imax(&mut self, left: Level, right: Level) -> Result<Level> {
        Ok(if self.is_never_zero(right)? {
            self.max(left, right)
        } else if right == Level::ZERO || matches!(self.numeral(left), Some(0 | 1)) || left == right
        {
            right
        } else {
            self.level(LevelNode::IMax(left, right))
        })
    }

    /// Whether the level is positive for all values of its parameters.
    pub fn is_never_zero(&mut self, level: Level) -> Result<bool> {
        self.step()?;
        Ok(match self.level_node(level) {
            LevelNode::Zero | LevelNode::Param(_) => false,
            LevelNode::Succ(_) => true,
            LevelNode::Max(left, right) => {
                self.is_never_zero(left)? || self.is_never_zero(right)?
            }
            LevelNode::IMax(_, right) => self.is_never_zero(right)?,
        })
    }

    /// Whether the level is zero for all values of its parameters.
    pub fn is_always_zero(&mut self, level: Level) -> Result<bool> {
        self.step()?;
        Ok(match self.level_node(level) {
            LevelNode::Zero => true,
            LevelNode::Param(_) | LevelNode::Succ(_) => false,
            LevelNode::Max(left, right) => {
                self.is_always_zero(left)? && self.is_always_zero(right)?
            }
            LevelNode::IMax(_, right) => self.is_always_zero(right)?,
        })
    }

    /// Finds a parameter that is not one of the given ones.
    pub fn undeclared_param(&mut self, level: Level, params: &[Name]) -> Result<Option<Name>> {
        self.step()?;
        if !self.level_has_param(level) {
            return Ok(None);
        }
        Ok(match self.level_node(level) {
            LevelNode::Zero => None,
            LevelNode::Param(name) => (!params.contains(&name)).then_some(name),
            LevelNode::Succ(below) => self.undeclared_param(below, params)?,
            LevelNode::Max(left, right) | LevelNode::IMax(left, right) => {
                match self.undeclared_param(left, params)? {
                    None => self.undeclared_param(right, params)?,
                    found => found,
                }
            }
        })
    }

    /// Replaces parameters by levels.
    pub fn level_with(&mut self, level: Level, params: &[Name], by: &[Level]) -> Result<Level> {
        self.step()?;
        if !self.level_has_param(level) {
            return Ok(level);
        }
        Ok(match self.level_node(level) {
            LevelNode::Zero => level,
            LevelNode::Param(name) => {
                params.iter().position(|&param| param == name).map_or(level, |at| by[at])
            }
            LevelNode::Succ(below) => {
                let new = self.level_with(below, params, by)?;
                self.succ(new)
            }
            LevelNode::Max(left, right) => {
                let new = (self.level_with(left, params, by)?, self.level_with(right, params, by)?);
                if new == (left, right) { level } else { self.max(new.0, new.1) }
            }
            LevelNode::IMax(left, right) => {
                let new = (self.level_with(left, params, by)?, self.level_with(right, params, by)?);
                if new == (left, right) { level } else { self.imax(new.0, new.1)? }
            }
        })
    }

    pub fn levels_with(&mut self, levels: Levels, params: &[Name], by: &[Level]) -> Result<Levels> {
        let old = self.list(levels).clone();
        let mut new = Vec::with_capacity(old.len());
        for &level in old.iter() {
            new.push(self.level_with(level, params, by)?);
        }
        Ok(if new[..] == old[..] { levels } else { self.levels(new.into()) })
    }

    /// The parameters themselves as levels.
    pub fn params(&mut self, names: &[Name]) -> Levels {
        let levels: Vec<Level> =
            names.iter().map(|&name| self.level(LevelNode::Param(name))).collect();
        self.levels(levels.into())
    }

    pub fn same_level(&mut self, left: Level, right: Level) -> Result<bool> {
        Ok(left == right || self.normal(left)? == self.normal(right)?)
    }

    pub fn same_levels(&mut self, left: Levels, right: Levels) -> Result<bool> {
        if left == right {
            return Ok(true);
        }
        let (left, right) = (self.list(left).clone(), self.list(right).clone());
        if left.len() != right.len() {
            return Ok(false);
        }
        for (&left, &right) in left.iter().zip(right.iter()) {
            if !self.same_level(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the first level is at least as large as the second.
    pub fn is_at_least(&mut self, left: Level, right: Level) -> Result<bool> {
        self.step()?;
        let (left, right) = (self.normal(left)?, self.normal(right)?);
        if left == right || right == Level::ZERO {
            return Ok(true);
        }
        let (left_node, right_node) = (self.level_node(left), self.level_node(right));
        if let LevelNode::Max(a, b) = right_node {
            return Ok(self.is_at_least(left, a)? && self.is_at_least(left, b)?);
        }
        if let LevelNode::Max(a, b) = left_node
            && (self.is_at_least(a, right)? || self.is_at_least(b, right)?)
        {
            return Ok(true);
        }
        if let LevelNode::IMax(a, b) = right_node {
            return Ok(self.is_at_least(left, a)? && self.is_at_least(left, b)?);
        }
        if let LevelNode::IMax(_, b) = left_node {
            return self.is_at_least(b, right);
        }
        let ((l, l_count), (r, r_count)) = (self.offset(left), self.offset(right));
        if l == r || r == Level::ZERO {
            return Ok(l_count >= r_count);
        }
        if l_count == r_count && l_count > 0 {
            return self.is_at_least(l, r);
        }
        Ok(false)
    }

    /// A total order in which a level is directly followed by its successor.
    fn is_before(&self, mut left: Level, mut right: Level) -> bool {
        let rank = |node| match node {
            LevelNode::Zero => 0,
            LevelNode::Succ(_) => 1,
            LevelNode::Max(..) => 2,
            LevelNode::IMax(..) => 3,
            LevelNode::Param(_) => 4,
        };
        loop {
            let ((l, l_count), (r, r_count)) = (self.offset(left), self.offset(right));
            if l == r {
                return l_count < r_count;
            }
            match (self.level_node(l), self.level_node(r)) {
                (LevelNode::Param(l), LevelNode::Param(r)) => return l < r,
                (LevelNode::Max(a, b), LevelNode::Max(c, d))
                | (LevelNode::IMax(a, b), LevelNode::IMax(c, d)) => {
                    (left, right) = if a == c { (b, d) } else { (a, c) };
                }
                (l, r) => return rank(l) < rank(r),
            }
        }
    }

    fn max_arguments(&mut self, level: Level, out: &mut Vec<Level>) -> Result<()> {
        self.step()?;
        if let LevelNode::Max(left, right) = self.level_node(level) {
            self.max_arguments(left, out)?;
            self.max_arguments(right, out)
        } else {
            out.push(level);
            Ok(())
        }
    }

    fn normal(&mut self, level: Level) -> Result<Level> {
        self.step()?;
        let (base, count) = self.offset(level);
        let (left, right) = match self.level_node(base) {
            LevelNode::Zero | LevelNode::Param(_) | LevelNode::Succ(_) => return Ok(level),
            LevelNode::IMax(left, right) => {
                let (left, right) = (self.normal(left)?, self.normal(right)?);
                let new = self.imax(left, right)?;
                return Ok(self.succ_times(new, count));
            }
            LevelNode::Max(left, right) => (left, right),
        };
        let (mut parts, mut arguments) = (Vec::new(), Vec::new());
        self.max_arguments(left, &mut parts)?;
        self.max_arguments(right, &mut parts)?;
        for part in parts {
            let part = self.normal(part)?;
            self.max_arguments(part, &mut arguments)?;
        }
        arguments.sort_by(|&left, &right| {
            if left == right {
                std::cmp::Ordering::Equal
            } else if self.is_before(left, right) {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        });
        // Numerals come first. Only the largest counts, and not even that if
        // something else has at least as many successors.
        let numerals = arguments.iter().take_while(|&&level| self.numeral(level).is_some()).count();
        if numerals > 0 {
            let largest = self.offset(arguments[numerals - 1]).1;
            let covered =
                arguments[numerals..].iter().any(|&level| self.offset(level).1 >= largest);
            arguments.drain(..if covered { numerals } else { numerals - 1 });
        }
        // Of levels that differ only in the number of successors, the last is
        // the largest.
        let mut kept: Vec<Level> = Vec::with_capacity(arguments.len());
        for argument in arguments {
            if let Some(last) = kept.last_mut()
                && self.offset(*last).0 == self.offset(argument).0
            {
                *last = argument;
            } else {
                kept.push(argument);
            }
        }
        let mut result = None;
        for &level in kept.iter().rev() {
            let level = self.succ_times(level, count);
            result = Some(match result {
                None => level,
                Some(result) => self.max(level, result),
            });
        }
        Ok(result.unwrap_or(level))
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicU32;

    use super::*;
    use crate::control::{Control, Meter};
    use crate::store::BaseBuilder;
    use crate::vectors::{Words, each, number};

    /// The value of a level when its parameters have the given values.
    fn value(store: &Store<'_>, level: Level, params: &[(Name, u32)]) -> u32 {
        let of = |level| value(store, level, params);
        match store.level_node(level) {
            LevelNode::Zero => 0,
            LevelNode::Succ(level) => of(level) + 1,
            LevelNode::Max(left, right) => of(left).max(of(right)),
            LevelNode::IMax(left, right) => match of(right) {
                0 => 0,
                right => of(left).max(right),
            },
            LevelNode::Param(name) => params.iter().find(|param| param.0 == name).unwrap().1,
        }
    }

    /// Answers of the checker about levels are compared with all values that
    /// the levels can have. A wrong yes would make the theory inconsistent. A
    /// no can be wrong, but not for levels without `imax`.
    #[test]
    fn answers_agree_with_values() {
        let mut base = BaseBuilder::new();
        let names = [base.path("u"), base.path("v")];
        let base = base.finish();
        let control = Control { deadline: None, end: AtomicU32::new(u32::MAX) };
        let mut store = Store::new(&base, Meter::new(&control, 1 << 20), 1 << 20);

        let mut levels = vec![Level::ZERO];
        levels.extend(names.map(|name| store.level(LevelNode::Param(name))));
        let mut plain = levels.clone();
        for _ in 0..2 {
            for (list, imax) in [(&mut levels, true), (&mut plain, false)] {
                let old: Vec<Level> = list.iter().copied().take(14).collect();
                for &left in &old {
                    list.push(store.level(LevelNode::Succ(left)));
                    for &right in &old {
                        list.push(store.level(LevelNode::Max(left, right)));
                        if imax {
                            list.push(store.level(LevelNode::IMax(left, right)));
                        }
                    }
                }
                list.sort_unstable();
                list.dedup();
            }
        }

        let assignments: Vec<[(Name, u32); 2]> =
            (0..16).map(|at| [(names[0], at / 4), (names[1], at % 4)]).collect();
        for (levels, complete) in [(&levels, false), (&plain, true)] {
            let values: Vec<Vec<u32>> = (levels.iter())
                .map(|&level| assignments.iter().map(|p| value(&store, level, p)).collect())
                .collect();
            for (&left, a) in levels.iter().zip(&values) {
                let never = store.is_never_zero(left).unwrap();
                assert!(!never || a.iter().all(|&value| value > 0));
                let always = store.is_always_zero(left).unwrap();
                assert!(!always || a.iter().all(|&value| value == 0));
                for (&right, b) in levels.iter().zip(&values) {
                    let pairs = || a.iter().zip(b);
                    let (same, at_least) = (a == b, pairs().all(|(a, b)| a >= b));
                    let found = store.same_level(left, right).unwrap();
                    assert!(found == same || (!found && !complete));
                    let found = store.is_at_least(left, right).unwrap();
                    assert!(found == at_least || (!found && !complete));
                    let max = store.max(left, right);
                    let imax = store.imax(left, right).unwrap();
                    for (params, (&a, &b)) in assignments.iter().zip(pairs()) {
                        assert_eq!(value(&store, max, params), a.max(b));
                        let expected = if b == 0 { 0 } else { a.max(b) };
                        assert_eq!(value(&store, imax, params), expected);
                    }
                }
            }
        }
    }

    fn read(store: &mut Store<'_>, params: &[Name], words: &mut Words<'_>) -> Level {
        let word = words.next().expect("a level");
        let mut part = || read(store, params, words);
        let node = match word {
            "0" => LevelNode::Zero,
            "S" => LevelNode::Succ(part()),
            "M" => LevelNode::Max(part(), part()),
            "I" => LevelNode::IMax(part(), part()),
            param => LevelNode::Param(params[number(param)]),
        };
        store.level(node)
    }

    #[test]
    fn answers_agree_with_the_verified_model() {
        let mut base = BaseBuilder::new();
        let params = ["p0", "p1", "p2"].map(|name| base.path(name));
        assert!(params.is_sorted());
        let base = base.finish();
        let control = Control { deadline: None, end: AtomicU32::new(u32::MAX) };
        let mut store = Store::new(&base, Meter::new(&control, 1 << 20), 1 << 20);
        each("levels.txt", |function, question, answer| {
            let store = &mut store;
            let left = read(store, &params, question);
            let mut right = || read(store, &params, question);
            let found = match function {
                "max" => {
                    let right = right();
                    Ok(store.max(left, right))
                }
                "imax" => {
                    let right = right();
                    store.imax(left, right)
                }
                "normal" => store.normal(left),
                "with" => {
                    let by = [right(), right()];
                    store.level_with(left, &params[..2], &by)
                }
                _ => {
                    let found = match function {
                        "never-zero" => store.is_never_zero(left),
                        "always-zero" => store.is_always_zero(left),
                        "same" => {
                            let right = right();
                            store.same_level(left, right)
                        }
                        "at-least" => {
                            let right = right();
                            store.is_at_least(left, right)
                        }
                        _ => panic!("unknown function {function}"),
                    };
                    let expected = answer.next().unwrap() == "1";
                    assert_eq!(found.unwrap(), expected, "{function} {left:?}");
                    return;
                }
            };
            assert_eq!(found.unwrap(), read(store, &params, answer), "{function} {left:?}");
        });
    }
}
