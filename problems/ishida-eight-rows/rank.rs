//! Assignment bounds for the occupancies 4 through 8.
//!
//! Input: eight nonempty leading words on the labels 1..d, separated
//! by spaces. The next letter of each row must lie outside 1..d.
//! Output: sum of five integer bounds, then the five bounds in order.
//!
//! The optional "inspect" mode reports the Pareto frontier for a
//! restriction of size 5 through 8 instead of a whole-market bound.
//! It is used by the independent checks.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};

const N: usize = 8;
const SCALE: u64 = 12;
const MAX_D: usize = 4;
const MASKS: usize = 1 << (MAX_D + 1);
const WIDTH: usize = 1 << N;
const TAIL: usize = N - 4;
const BASES: [usize; 2] = [3, 4];

#[derive(Clone, Copy, Debug, Default)]
struct Row {
    // Decimal encoding, 1..4 distinct nonzero digits.
    code: u16,
    first: usize,
    len: usize,
    // One-based position in the known prefix. Zero means absent.
    at: [usize; MAX_D],
}
impl Row {
    fn parse(s: &str, d: usize) -> Self {
        let mut row = Self::default();
        for ch in s.bytes() {
            assert!(ch >= b'1' && (ch - b'1') < d as u8);
            let r = (ch - b'1') as usize;
            assert_eq!(row.at[r], 0);
            if row.len == 0 {
                row.first = r;
            }
            row.len += 1;
            row.at[r] = row.len;
            row.code = row.code * 10 + (r + 1) as u16;
        }
        assert!(row.len > 0);
        row
    }
}

#[derive(Clone, Copy)]
struct Slots {
    d: usize,
    occupied: usize, // mask of occupied named receivers
    last: usize,     // d means an unnamed receiver with a single offer
    ordinary: usize, // number of other occupied unnamed receivers
}
impl Slots {
    // r < d is a named receiver. Slot d is the special unnamed last
    // receiver. Slot d+1 stands for any ordinary unnamed receiver.
    fn options(self, row: Row, k: usize) -> [u8; MAX_D + 2] {
        let d = self.d;
        let mut out = [0; MAX_D + 2];
        for r in 0..=d + 1 {
            if r < d && self.occupied & (1 << r) == 0 {
                continue;
            }
            if r == d && self.last != d {
                continue;
            }
            if r == d + 1 && self.ordinary == 0 {
                continue;
            }
            // The held offer of a named receiver listed in the word
            // has its exact known position. A missing named receiver
            // could appear only after the first unnamed offer.
            let mut hi = k - usize::from(r != self.last);
            let mut lo = row.len + 1;
            if r < d {
                if row.at[r] != 0 {
                    lo = row.at[r];
                    hi = hi.min(lo);
                } else {
                    lo = row.len + 2;
                }
            }
            // An unoccupied receiver cannot be visited. Only the one
            // row holding the designated last receiver can visit it.
            for j in 0..d {
                if row.at[j] != 0 && (self.occupied & (1 << j) == 0 || j == self.last && r != j) {
                    hi = hi.min(row.at[j] - 1);
                }
            }
            // Going past the first unnamed offer needs a distinct
            // ordinary unnamed receiver other than the destination.
            if self.ordinary == usize::from(r == d + 1) {
                hi = hi.min(row.len + 1);
            }
            if lo <= hi {
                out[r] = hi as u8;
            }
        }
        out
    }
}

type Ranks = [u8; N];

fn dominates(x: &Ranks, y: &Ranks) -> bool {
    x.iter().zip(y).all(|(a, b)| a >= b)
}

fn record(front: &mut Vec<Ranks>, ranks: Ranks) {
    if front.iter().any(|q| dominates(q, &ranks)) {
        return;
    }
    front.retain(|q| !dominates(&ranks, q));
    front.push(ranks);
}

// Keep only maximal sorted vectors at every DP state. Inserting a
// common number and sorting preserves coordinatewise dominance.
fn insert(mut ranks: Ranks, pos: usize, val: u8) -> Ranks {
    let mut i = pos;
    while i != 0 && ranks[i - 1] > val {
        ranks[i] = ranks[i - 1];
        i -= 1;
    }
    ranks[i] = val;
    ranks
}

type Layer = [Vec<Ranks>; MASKS];

#[derive(Default)]
struct Workspace {
    old: Layer,
    new: Layer,
    front: Vec<Ranks>,
}
impl Workspace {
    fn assign(&mut self, rows: &[Row], slots: Slots) {
        let d = slots.d;
        let goal = slots.occupied | if slots.last == d { 1 << d } else { 0 };
        for cell in &mut self.old[..=goal] {
            cell.clear();
        }
        self.old[0].push([0; N]);
        for (i, &row) in rows.iter().enumerate() {
            let opts = slots.options(row, rows.len());
            if opts[..d + 2].iter().all(|&x| x == 0) {
                return;
            }
            for cell in &mut self.new[..=goal] {
                cell.clear();
            }
            let mut any = false;
            for (mask, cell) in self.old[..=goal].iter().enumerate() {
                if cell.is_empty() {
                    continue;
                }
                for (r, &val) in opts[..d + 2].iter().enumerate() {
                    if val == 0 {
                        continue;
                    }
                    let bit = if r == d + 1 {
                        // i minus the number of used distinguished
                        // slots is the number of used ordinary slots.
                        if i - mask.count_ones() as usize >= slots.ordinary {
                            continue;
                        }
                        0
                    } else {
                        1 << r
                    };
                    if mask & bit != 0 {
                        continue;
                    }
                    for q in cell {
                        record(&mut self.new[mask | bit], insert(*q, i, val))
                    }
                    any = true;
                }
            }
            if !any {
                return;
            }
            std::mem::swap(&mut self.old, &mut self.new);
        }
        for q in &self.old[goal] {
            record(&mut self.front, *q)
        }
    }
    fn frontier(&mut self, rows: &[Row], d: usize) -> &[Ranks] {
        self.front.clear();
        let k = rows.len();
        let mut mandatory = 0usize;
        let mut bids = [0; MAX_D];
        for row in rows {
            mandatory |= 1 << row.first;
            bids[row.first] += 1;
        }
        for occupied in mandatory..(1 << d) {
            if occupied & mandatory != mandatory || k - occupied.count_ones() as usize > N - d {
                continue;
            }
            // k>=5>d, so at least one receiver is unnamed.
            for last in 0..=d {
                if last != d && (occupied & (1 << last) == 0 || bids[last] > 1) {
                    continue;
                }
                let ordinary = k - occupied.count_ones() as usize - usize::from(last == d);
                self.assign(
                    rows,
                    Slots {
                        d,
                        occupied,
                        last,
                        ordinary,
                    },
                );
            }
        }
        assert!(!self.front.is_empty(), "{rows:?}");
        &self.front
    }
}

#[derive(Clone, Copy, Default)]
struct Scores {
    // At [h-4][j] store the largest joint score in this restriction
    // for the j-th base (3, 4, h), scaled by 12.
    peak: [[u64; 3]; TAIL],
}

// Split the elementary symmetric sums into rows at ranks <= h and
// rows beyond h. Omitting more than h of the former is impossible.
fn weight(q: &[u8], h: usize, b: usize) -> u64 {
    let extra = q.len() - h;
    let mut low = [0_u64; TAIL + 1];
    let mut high = low;
    low[0] = 1;
    high[0] = 1;
    let mut count = 0usize;
    for &rank in q {
        let rank = rank as usize;
        let x = h.min(rank).saturating_sub(b) as u64;
        let e = if rank <= h {
            count += 1;
            &mut low
        } else {
            &mut high
        };
        for i in (1..=extra).rev() {
            e[i] += x * e[i - 1]
        }
    }
    let mut total = 0_u64;
    for i in count.saturating_sub(h)..=extra {
        for j in 0..=extra - i {
            total += low[i] * high[j]
        }
    }
    total
}

fn scores(front: &[Ranks], k: usize) -> Scores {
    let t = (N + 1 - k) as u32;
    assert_eq!(SCALE % u64::from(t), 0);
    let mut a = Scores::default();
    for ranks in front {
        let q = &ranks[..k];
        for h in 4..k {
            for (j, b) in [BASES[0], BASES[1], h].into_iter().enumerate() {
                let powers = q
                    .iter()
                    .map(|&r| (b.min(r as usize) as u64).pow(t))
                    .sum::<u64>();
                let extra = if b == h {
                    0
                } else {
                    weight(q, h, b).saturating_sub(1)
                };
                let term = SCALE * extra * (b as u64).pow(t - 1) + (SCALE / u64::from(t)) * powers;
                a.peak[h - 4][j] = a.peak[h - 4][j].max(term);
            }
        }
    }
    a
}

struct Solver {
    d: usize,
    work: Workspace,
    cache: HashMap<u128, Scores>,
}
impl Solver {
    fn costs(&mut self, rows: &[Row], mask: usize) -> Scores {
        let mut key = 0u128;
        for (i, row) in rows.iter().enumerate() {
            if mask & (1 << i) != 0 {
                key = key << 16 | row.code as u128;
            }
        }
        *self.cache.entry(key).or_insert_with(|| {
            let mut set = [Row::default(); N];
            let mut k = 0;
            for (i, row) in rows.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    set[k] = *row;
                    k += 1;
                }
            }
            scores(self.work.frontier(&set[..k], self.d), k)
        })
    }

    fn layers(&mut self, rows: &[Row]) -> [u64; TAIL + 1] {
        assert_eq!(rows.len(), N);
        if self.cache.len() > 900_000 {
            self.cache.clear();
        }
        // The empty product on all eight rows contributes one.
        let mut sum = [[SCALE; 3]; TAIL];
        for s in 1usize..WIDTH {
            let k = s.count_ones() as usize;
            if k <= 4 {
                continue;
            }
            let scores = self.costs(rows, s);
            for h in 4..k {
                for j in 0..3 {
                    sum[h - 4][j] += scores.peak[h - 4][j];
                }
            }
        }
        let mut out = [1u64; TAIL + 1];
        for i in 0..TAIL {
            out[i] = *sum[i].iter().min().unwrap() / SCALE;
        }
        out
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let d = args[0].parse().unwrap();
    assert!(d == 3 || d == 4);
    let inspect = args.len() == 2 && args[1] == "inspect";
    assert!(args.len() == 1 || inspect);
    let mut solver = Solver {
        d,
        work: Workspace::default(),
        cache: HashMap::new(),
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut rows: Vec<_> = line.split_whitespace().map(|s| Row::parse(s, d)).collect();
        rows.sort_unstable_by_key(|r| r.code);
        if inspect {
            let k = rows.len();
            assert!((5..=N).contains(&k));
            let mut f = solver.work.frontier(&rows, d).to_vec();
            f.sort_unstable();
            let words: Vec<String> = f
                .iter()
                .map(|q| q[..k].iter().map(|x| char::from(b'0' + x)).collect())
                .collect();
            writeln!(out, "{}", words.join(" ")).unwrap();
        } else {
            let u = solver.layers(&rows);
            writeln!(
                out,
                "{} {} {} {} {} {}",
                u.iter().sum::<u64>(),
                u[0],
                u[1],
                u[2],
                u[3],
                u[4]
            )
            .unwrap();
        }
    }
}
