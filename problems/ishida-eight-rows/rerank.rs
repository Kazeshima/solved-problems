//! Independent verifier for the same eight-row rank inequalities.
//!
//! Use labelled receiver sets, tests at each possible rank, and direct
//! enumeration of assignments. There is no Pareto pruning. The only
//! symmetry reduction among destinations orders interchangeable unnamed
//! receivers by the time at which they are assigned. The two objectives
//! are tabulated by histograms of ranks. Use literal subsets and the
//! equivalent signed sum with power deficits.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};

const WIDTH: usize = 12;
const NAMES: usize = 65;

// Words are stored by a serial number in 1..64. Generate every
// nonempty word with distinct letters, including each proper prefix.
fn words(d: usize) -> Vec<Vec<usize>> {
    let mut list = vec![Vec::new()];
    let mut at = 0;
    while at < list.len() {
        for r in 0..d {
            if !list[at].contains(&r) {
                let mut v = list[at].clone();
                v.push(r);
                list.push(v)
            }
        }
        at += 1;
    }
    assert!(list.len() <= NAMES);
    list
}

fn possible(d: usize, word: &[usize], used: u16, last: usize, slot: usize, q: usize) -> bool {
    // Proposals before q have to miss both the chosen destination
    // and the sole bidder's receiver. Check the visible ones first.
    let mut free = used & !(1 << last) & !(1 << slot);
    for &r in word.iter().take(q - 1) {
        if free & (1 << r) == 0 {
            return false;
        }
        free ^= 1 << r;
    }
    if q <= word.len() {
        return word[q - 1] == slot;
    }
    if q == word.len() + 1 {
        return slot >= d;
    }
    // An intervening prefix can be filled from the unused receivers
    // as long as there is an unnamed receiver to put first.
    free.count_ones() as usize >= q - 1 - word.len() && free >> d != 0
}

#[derive(Clone, Copy, Default)]
struct Choices {
    mask: u16,
    rank: [u8; WIDTH],
}

struct Plan {
    used: u16,
    special: u16,
    opts: [Choices; NAMES],
}

impl Plan {
    fn all(k: usize, d: usize, labels: &[Vec<usize>]) -> Vec<Plan> {
        let mut out = Vec::new();
        for named in 0_u16..1 << d {
            let other = k - named.count_ones() as usize;
            if other > 8 - d {
                continue;
            }
            let used = named | ((1 << other) - 1) << d;
            for last in 0..=d {
                if used & (1 << last) == 0 {
                    continue;
                }
                let mut opts = [Choices::default(); NAMES];
                for (idx, word) in labels.iter().enumerate().skip(1) {
                    for r in 0..WIDTH {
                        if used & (1 << r) == 0 {
                            continue;
                        }
                        if let Some(q) =
                            (1..=k).rev().find(|&q| possible(d, word, used, last, r, q))
                        {
                            opts[idx].mask |= 1 << r;
                            opts[idx].rank[r] = q as u8;
                        }
                    }
                }
                out.push(Plan {
                    used,
                    special: named | (1 << last),
                    opts,
                });
            }
        }
        out
    }

    fn enumerate(&self, rows: &[usize], pool: &mut Vec<u32>) {
        fn search(options: &[Choices], free: u16, special: u16, code: u32, pool: &mut Vec<u32>) {
            let Some((head, rest)) = options.split_first() else {
                pool.push(code);
                return;
            };
            let ordinary = free & !special;
            let mut candidates =
                head.mask & ((free & special) | (ordinary & ordinary.wrapping_neg()));
            while candidates != 0 {
                let bit = candidates & candidates.wrapping_neg();
                candidates ^= bit;
                let rank = head.rank[bit.trailing_zeros() as usize];
                search(
                    rest,
                    free ^ bit,
                    special,
                    code + (1 << (4 * (rank - 1))),
                    pool,
                )
            }
        }
        let mut opts = [Choices::default(); 8];
        let mut union = 0;
        for (i, &r) in rows.iter().enumerate() {
            opts[i] = self.opts[r];
            if opts[i].mask == 0 {
                return;
            }
            union |= opts[i].mask;
        }
        if union != self.used {
            return;
        }
        let active = &mut opts[..rows.len()];
        active.sort_unstable_by_key(|x| x.mask.count_ones());
        search(active, self.used, self.special, 0, pool);
    }
}

#[derive(Clone, Copy)]
struct Bounds {
    peak: [[i64; 3]; 4],
}

impl Bounds {
    const EMPTY: Self = Self {
        peak: [[i64::MIN; 3]; 4],
    };

    fn new(code: u32) -> Self {
        let mut q = Vec::new();
        for i in 0..8 {
            for _ in 0..((code >> (4 * i)) & 15) {
                q.push(i + 1)
            }
        }
        let n = q.len();
        let mut ans = Self::EMPTY;
        let t = (9 - n) as u32;
        for h in 4..n {
            for (j, b) in [3, 4, h].into_iter().enumerate() {
                let mut weight = 0;
                for set in 0_u16..(1 << n) {
                    let chosen = set.count_ones() as usize;
                    if chosen > n - h {
                        continue;
                    }
                    let mut term = 1_i64;
                    let mut long = 0;
                    for (i, &r) in q.iter().enumerate() {
                        if set & (1 << i) != 0 {
                            term *= r.min(h).saturating_sub(b) as i64
                        } else if r > h {
                            long += 1
                        }
                    }
                    if long + chosen >= n - h {
                        weight += term
                    }
                }
                let deficit: i64 = q
                    .iter()
                    .map(|&r| (b as i64).pow(t) - (b.min(r) as i64).pow(t))
                    .sum();
                ans.peak[h - 4][j] =
                    12 * weight.max(1) * (b as i64).pow(t - 1) - 12 * deficit / (t as i64);
            }
        }
        ans
    }

    fn include(&mut self, other: &Self) {
        for (v, w) in self
            .peak
            .iter_mut()
            .flatten()
            .zip(other.peak.iter().flatten())
        {
            *v = (*v).max(*w)
        }
    }
}

#[derive(Default)]
struct Verifier {
    plan: [Vec<Plan>; 9],
    memo: HashMap<u64, Bounds>,
    hist: HashMap<u32, Bounds>,
    pool: Vec<u32>,
}

impl Verifier {
    fn restricted(&mut self, code: u64, rows: &[usize]) -> Bounds {
        if let Some(&v) = self.memo.get(&code) {
            return v;
        }
        self.pool.clear();
        for plan in &self.plan[rows.len()] {
            plan.enumerate(rows, &mut self.pool);
        }
        assert!(!self.pool.is_empty());
        self.pool.sort_unstable();
        self.pool.dedup();
        let mut v = Bounds::EMPTY;
        for &counts in &self.pool {
            v.include(
                self.hist
                    .entry(counts)
                    .or_insert_with(|| Bounds::new(counts)),
            )
        }
        self.memo.insert(code, v);
        v
    }

    fn bound(&mut self, full: &[usize]) -> [i64; 5] {
        assert_eq!(full.len(), 8);
        if self.memo.len() > 900000 {
            self.memo.clear()
        }
        let mut stats = [Bounds::EMPTY; 256];
        for (s, data) in stats.iter_mut().enumerate() {
            if s.count_ones() < 5 {
                continue;
            }
            let mut code = 0_u64;
            let mut rows = [0; 8];
            let mut len = 0;
            for (p, &row) in full.iter().enumerate() {
                if s & (1 << p) != 0 {
                    rows[len] = row;
                    len += 1;
                    code = code * 100 + row as u64;
                }
            }
            *data = self.restricted(code, &rows[..len]);
        }
        let mut out = [1_i64; 5];
        for h in 4..=7 {
            let mut best = i64::MAX;
            for (j, b) in [3, 4, h].into_iter().enumerate() {
                let mut sum = 0;
                for (s, data) in stats.iter().enumerate() {
                    let k = s.count_ones() as usize;
                    if k == h {
                        sum += 12 * (b as i64).pow((8 - h) as u32)
                    }
                    if k > h {
                        sum += data.peak[h - 4][j]
                    }
                }
                assert!(sum >= 12);
                best = best.min(sum / 12)
            }
            out[h - 4] = best
        }
        out
    }
}

fn main() {
    let d: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(d == 3 || d == 4);
    let names = words(d);
    let ids: HashMap<_, _> = names
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, w)| {
            (
                w.iter()
                    .map(|&r| (b'1' + r as u8) as char)
                    .collect::<String>(),
                i,
            )
        })
        .collect();
    let mut test = Verifier::default();
    for k in 5..=8 {
        test.plan[k] = Plan::all(k, d, &names)
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut full: Vec<_> = line.split_whitespace().map(|w| ids[w]).collect();
        full.sort_unstable();
        let a = test.bound(&full);
        writeln!(
            out,
            "{} {} {} {} {} {}",
            a.iter().sum::<i64>(),
            a[0],
            a[1],
            a[2],
            a[3],
            a[4]
        )
        .unwrap();
    }
}
