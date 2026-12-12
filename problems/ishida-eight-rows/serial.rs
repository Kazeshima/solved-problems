//! Independent serial verifier. Fix the rows in type order and
//! interleave first priority lists subject only to the order within
//! each type. For each restriction add one proposer and follow its
//! rejection chain. Use inclusion-exclusion for positive groups.
//!
//! Usage: serial joint joint.tsv, or serial caps selected.tsv.
//! A cap input may be any subset of lines from the cap tables.

use std::{
    env,
    fs::File,
    io::{BufRead, BufReader},
};

const N: usize = 8;
const FREE: u8 = 8;
type Order = [u8; N];
type Ranks = [Order; N];

#[derive(Default)]
struct Market {
    n: usize,
    groups: usize,
    length: Order,
    rows: [[u8; 3]; N],
    first: [usize; 3],
    columns: usize,
}
impl Market {
    fn push(&mut self, word: &[u8]) {
        let i = self.n;
        assert!(!word.is_empty() && word.len() <= 3);
        self.length[i] = word.len() as u8;
        self.first[word[0] as usize] |= 1 << i;
        for (j, &r) in word.iter().enumerate() {
            assert!((r as usize) < N && !word[..j].contains(&r));
            self.rows[i][j] = r;
            self.columns = self.columns.max(r as usize + 1);
        }
        self.n += 1;
    }
    fn cap(fields: &[&str]) -> Self {
        assert_eq!(fields.len(), 7);
        let mut v = Self::default();
        for a in 0..3 {
            let start = v.n;
            for (t, c) in fields[1 + a].bytes().enumerate() {
                let next = if t % 2 == 1 { (a + 1) % 3 } else { (a + 2) % 3 };
                let row = [a as u8, next as u8, (3 - a - next) as u8];
                let len = [1, 2, 2, 3, 3][t];
                for _ in 0..c - b'0' {
                    v.push(&row[..len]);
                }
            }
            assert_eq!(v.n - start, (fields[0].as_bytes()[a] - b'0') as usize);
            if v.n > start {
                v.groups += 1;
            }
        }
        v
    }
    fn joint(fields: &[&str]) -> Self {
        assert_eq!(fields.len(), 10);
        let mut v = Self {
            groups: 2,
            ..Self::default()
        };
        for word in &fields[..N] {
            v.push(&word.bytes().map(|x| x - b'1').collect::<Vec<_>>());
        }
        v
    }
    fn priority_lists(&self, r: usize) -> Vec<Order> {
        fn interleave(
            unused: usize,
            next: u8,
            prev: &[usize; N],
            old: Order,
            out: &mut Vec<Order>,
        ) {
            if unused == 0 {
                out.push(old);
                return;
            }
            for p in 0..N {
                if unused & (1 << p) != 0 && prev[p] & unused == 0 {
                    let mut row = old;
                    row[p] = next;
                    interleave(unused ^ (1 << p), next + 1, prev, row, out);
                }
            }
        }
        let mut start = [0; N];
        let mut prev = [0usize; N];
        let mut candidates = 0;
        for p in 0..self.n {
            let size = self.length[p] as usize;
            let word = &self.rows[p][..size];
            if word[size - 1] as usize == r {
                start[p] = (16 + p) as u8;
            } else if word.contains(&(r as u8)) {
                candidates |= 1 << p;
                if word[0] as usize == r {
                    // Equal initial words are interchangeable. Fix
                    // the order of these copies at the first receiver.
                    for q in 0..p {
                        if &self.rows[q][..self.length[q] as usize] == word {
                            prev[p] |= 1 << q;
                        }
                    }
                }
            }
        }
        let mut orders = Vec::new();
        interleave(candidates, 1, &prev, start, &mut orders);
        orders
    }
}

#[derive(Clone, Copy)]
struct Run {
    count: Order,
    owner: Order,
    occupied: u8,
}
impl Run {
    const EMPTY: Run = Run {
        count: [0; N],
        owner: [FREE; N],
        occupied: 0,
    };

    fn add(&mut self, mut p: usize, v: &Market, ranks: &Ranks) {
        while self.count[p] < v.length[p] {
            let r = v.rows[p][self.count[p] as usize] as usize;
            self.count[p] += 1;
            let q = self.owner[r];
            if q == FREE {
                self.owner[r] = p as u8;
                self.occupied |= 1 << r;
                return;
            }
            if ranks[r][p] > ranks[r][q as usize] {
                self.owner[r] = p as u8;
                p = q as usize;
            }
        }
    }
}

#[derive(Default)]
struct Maximum {
    count: u64,
    mixed: u32,
    with_colour: u32,
    witness: Ranks,
}

impl Maximum {
    fn evaluate(&mut self, market: &Market, ranks: &Ranks, joint: bool) {
        let size = 1 << market.n;
        let mut runs = [Run::EMPTY; 1 << N];
        for s in 1usize..size {
            let p = s.trailing_zeros() as usize;
            let mut x = runs[s & (s - 1)];
            x.add(p, market, ranks);
            runs[s] = x;
        }
        let mut total = 0;
        let mut active = 0;
        let need = (1u8 << market.groups) - 1;
        for k in 1usize..size {
            let occ = runs[k].occupied;
            if occ & need != need {
                continue;
            }
            if joint && occ.count_ones() > 3 {
                continue;
            }
            let mut absent = 0usize;
            for g in 0..market.groups {
                if k & market.first[g] == 0 {
                    absent |= 1 << g;
                }
            }
            let mut omit = absent;
            let mut subtotal = 0i32;
            loop {
                // Inactive rows are necessarily present. For every
                // omitted group force its other counters to zero.
                let mut free = (size - 1) ^ k;
                for g in 0..market.groups {
                    if omit >> g & 1 != 0 {
                        free &= !market.first[g];
                    }
                }
                let mut ways = 1i32;
                while free != 0 {
                    let p = free.trailing_zeros() as usize;
                    free &= free - 1;
                    ways *= runs[k | (1 << p)].count[p] as i32;
                }
                if omit.count_ones() % 2 == 0 {
                    subtotal += ways
                } else {
                    subtotal -= ways
                }
                if omit == 0 {
                    break;
                }
                omit = (omit - 1) & absent;
            }
            assert!(subtotal >= 0);
            total += subtotal as u32;
            if market.groups == 2 && occ & 4 != 0 {
                active += subtotal as u32;
            }
        }
        self.count += 1;
        if total > self.mixed {
            self.mixed = total;
            self.witness = *ranks;
        }
        self.with_colour = self.with_colour.max(active);
    }
    fn walk(
        &mut self,
        v: &Market,
        orders: &[Vec<Order>],
        ranks: &mut Ranks,
        r: usize,
        joint: bool,
    ) {
        if r == orders.len() {
            self.evaluate(v, ranks, joint);
            return;
        }
        for o in &orders[r] {
            ranks[r] = *o;
            self.walk(v, orders, ranks, r + 1, joint);
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    assert_eq!(args.len(), 2);
    let joint = match args[0].as_str() {
        "joint" => true,
        "caps" => false,
        _ => panic!("Use caps or joint"),
    };
    let mut total = 0u64;
    let mut lines = 0;
    for line in BufReader::new(File::open(&args[1]).unwrap()).lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        let v = if joint {
            Market::joint(&fields)
        } else {
            Market::cap(&fields)
        };
        let orders: Vec<_> = (0..v.columns).map(|r| v.priority_lists(r)).collect();
        let mut best = Maximum::default();
        best.walk(&v, &orders, &mut [[0; N]; N], 0, joint);
        let offset = if joint { N } else { 4 };
        assert_eq!(best.count, fields[offset].parse::<u64>().unwrap(), "{line}");
        assert_eq!(
            best.mixed,
            fields[offset + 1].parse::<u32>().unwrap(),
            "{line}"
        );
        if !joint {
            assert_eq!(
                best.with_colour,
                fields[offset + 2].parse::<u32>().unwrap(),
                "{line}"
            );
        } else {
            // The one-based strongest-first orders form an explicit
            // witness for a direct state search independent of grids.
            print!("{line}");
            for col in &best.witness[..v.columns] {
                let mut rows: Vec<_> = (0..v.n).collect();
                rows.sort_by_key(|&p| std::cmp::Reverse(col[p]));
                print!("\t");
                for p in rows {
                    print!("{}", p + 1);
                }
            }
            println!();
        }
        total += best.count;
        lines += 1;
    }
    assert!(lines > 0);
    eprintln!("Verified {total} priority profiles on {lines} table lines");
}
