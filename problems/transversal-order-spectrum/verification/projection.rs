//! Independent search by greedy orthogonal projection.
//! Columns are sorted within equal prefix histories. At each step try
//! the remaining row of greatest squared projected norm, breaking ties
//! by the largest mask up to prefix-preserving coordinate permutations.
//! The affine column stays fixed throughout. See projection.md.
use std::collections::{BTreeMap, BTreeSet};

type Mask = u16;
const L: usize = 10;
type Matrix = [[i64; L]; L];

struct Census {
    n: usize, // order of the sign matrix, one more than the qubit count
    cutoff: i64,
    goal: i64,
    all: Mask,
    powers: [i64; L + 1],
    lookup: Vec<[Mask; 1024]>,
    visits: [usize; L + 1],
    leaves: BTreeMap<(i64, i64), usize>,
    angles: BTreeSet<(i64, Vec<i64>)>,
}

fn each_bit(mut mask: Mask, mut f: impl FnMut(usize)) {
    while mask > 0 {
        f(mask.trailing_zeros() as usize);
        mask &= mask - 1;
    }
}

/// Insert the ones at the highest positions of each block. This table
/// handles only bit masks. It contains no determinant or spectrum data.
fn table(n: usize) -> Vec<[Mask; 1024]> {
    let mut list = Vec::new();
    for split in 0..(1 << (n - 1)) {
        let mut row = [0; 1024];
        for bits in 0..(1 << n) {
            let mut last = 0;
            let mut canonical = 0;
            each_bit(split | (1 << (n - 1)), |i| {
                let end = i + 1;
                let block: Mask = (1 << end) - (1 << last);
                let one = (bits & block).count_ones() as usize;
                canonical |= (1 << end) - (1 << (end - one));
                last = end;
            });
            row[bits as usize] = canonical;
        }
        list.push(row);
    }
    list
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

/// Fraction-free Gauss–Jordan elimination on [C | I].
/// At termination the two blocks are s I and s C^{-1}, s = ± det C.
fn inverse(n: usize, rows: &[Mask; L], d: i64) -> Matrix {
    let mut a = [[0i64; 2 * L]; L];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = i64::from((rows[i + 1] >> j) & 1);
        }
        a[i][n + i] = 1;
    }
    let mut scale = 1;
    for k in 0..n {
        let pivot = (k..n).find(|&r| a[r][k] != 0).unwrap();
        a.swap(pivot, k);
        let s = a[k][k];
        for i in 0..n {
            if k == i {
                continue;
            }
            let t = a[i][k];
            for j in 0..2 * n {
                let b = s * a[i][j] - t * a[k][j];
                assert_eq!(b % scale, 0);
                a[i][j] = b / scale;
            }
        }
        scale = s;
    }
    assert_eq!(scale.abs(), d);
    let mut result = [[0; L]; L];
    for i in 0..n {
        result[i][..n].copy_from_slice(&a[i][n..2 * n]);
    }
    for i in 0..n {
        for j in 0..n {
            let check: i64 = (0..n)
                .filter(|k| rows[i + 1] & (1 << k) != 0)
                .map(|k| result[k][j])
                .sum();
            assert_eq!(check, if i == j { scale } else { 0 });
        }
    }
    result
}

/// A primitive column combination of the scaled inverse is sufficient.
/// A search failure aborts the cross-check.
fn character(n: usize, d: i64, b: &Matrix) -> Vec<i64> {
    for bits in 1..(1 << n) {
        let mut v = vec![0; n];
        for i in 0..n {
            each_bit(bits, |k| v[i] += b[i][k]);
        }
        if v.iter().copied().fold(d, gcd) != 1 {
            continue;
        }
        let mut best = vec![d; n];
        for unit in 1..d {
            if gcd(unit, d) != 1 {
                continue;
            }
            let mut list = Vec::with_capacity(n);
            for &x in &v {
                let z = (x * unit).abs() % d;
                list.push(if 2 * z <= d { z } else { d - z });
            }
            list.sort();
            best = best.min(list);
        }
        return best;
    }
    panic!("No primitive subset of columns")
}

impl Census {
    fn new(n: usize, cutoff: i64) -> Self {
        Self {
            n,
            cutoff,
            goal: (cutoff << (n - 1)).pow(2),
            all: (1 << n) - 1,
            powers: std::array::from_fn(|i| (n as i64).pow(i as u32)),
            lookup: table(n),
            visits: [0; L + 1],
            leaves: BTreeMap::new(),
            angles: BTreeSet::new(),
        }
    }

    fn leaf(&mut self, gram: i64, rows: &[Mask; L]) {
        let det = gram.isqrt();
        assert_eq!(det * det, gram);
        let d = det >> (self.n - 1);
        assert_eq!(d << (self.n - 1), det);
        assert!(d >= self.cutoff);
        let n = self.n - 1;
        let b = inverse(n, rows, d);
        let q = d / b.iter().flatten().copied().fold(d, gcd);
        *self.leaves.entry((d, q)).or_default() += 1;
        if q >= self.cutoff {
            assert_eq!(d, q);
            let a = character(n, d, &b);
            self.angles.insert((d, a));
        }
    }

    fn step(
        &mut self,
        k: usize,
        rows: &mut [Mask; L],
        split: Mask,
        gram: i64,
        projector: &Matrix,
        candidates: &[Mask],
    ) {
        let n = self.n;
        let left = n - k;
        self.visits[k] += 1;
        if left == 0 {
            self.leaf(gram, rows);
            return;
        }
        // A row that can occur anywhere in the completion must satisfy
        // e*n^(left-1) >= goal. For the next (greedy) row, every
        // remaining projected length is bounded by the current one.
        let mut admissible = Vec::new();
        let mut options = Vec::new();
        let bound = (self.goal as i128) * (gram as i128).pow((left - 1) as u32);
        for &bits in candidates {
            // Previous rows include all ones. Thus P * 1 = 0 and
            // x^t P x = 4 times the sum over the negative principal block.
            let mut e = 0;
            each_bit(bits, |i| each_bit(bits, |j| e += projector[i][j]));
            e *= 4;
            if e * self.powers[left - 1] < self.goal {
                continue;
            }
            let can = self.lookup[split as usize][bits as usize];
            admissible.push((e, can, bits));
            if bits == can && (e as i128).pow(left as u32) >= bound {
                options.push((e, can));
            }
        }
        if admissible.len() < left {
            return;
        }
        for (e, x) in options {
            let mut next = Vec::new();
            for &(f, c, bits) in &admissible {
                if (f, c) > (e, x) {
                    continue;
                }
                let dist = (bits ^ x).count_ones() as usize;
                if 2 <= dist && dist <= n - 2 {
                    next.push(bits)
                }
            }
            if next.len() + 1 < left {
                continue;
            }
            // Rank-one update of the complementary orthogonal projector,
            // multiplied by the new Gram determinant to stay integral.
            let mut a = [[0; L]; L];
            let mut v = [0; L];
            for i in 0..n {
                each_bit(x, |j| v[i] -= 2 * projector[i][j]);
            }
            for i in 0..n {
                for j in 0..n {
                    let t =
                        (e as i128) * (projector[i][j] as i128) - (v[i] as i128) * (v[j] as i128);
                    assert_eq!(t % gram as i128, 0);
                    a[i][j] = i64::try_from(t / gram as i128).unwrap();
                }
            }
            rows[k] = x;
            let breaks = (x ^ (x >> 1)) & (self.all >> 1);
            self.step(k + 1, rows, split | breaks, e, &a, &next);
        }
    }

    fn run(&mut self) {
        let n = self.n;
        let p: Matrix = std::array::from_fn(|i| {
            std::array::from_fn(|j| if i == j { n as i64 - 1 } else { -1 })
        });
        // The last column (the high bit) stays constant, so all physical
        // masks are strictly below 2^(n-1). The corresponding initial
        // boundary prevents any mixing with the affine column.
        let masks: Vec<_> = (1..=self.all / 2)
            .filter(|x| {
                let w = x.count_ones() as usize;
                2 <= w && w <= n - 2
            })
            .collect();
        self.step(1, &mut [0; L], 1 << (n - 2), n as i64, &p, &masks);
        println!("n={} cutoff={}", n - 1, self.cutoff);
        println!("  projection nodes {:?}", &self.visits[1..=n]);
        for (&(d, q), &hits) in &self.leaves {
            println!("  delta={d} denominator={q} leaves={hits}");
        }
        for (m, angles) in &self.angles {
            println!("  angle {m} {angles:?}");
        }
    }
}

fn main() {
    for (n, d) in [(8, 17), (9, 37), (10, 99)] {
        Census::new(n, d).run();
    }
}
