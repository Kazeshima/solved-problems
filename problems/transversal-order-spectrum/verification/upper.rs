//! Exact sign-matrix enumeration for the upper bounds. No external crates.
//! See the proof for the normalization and pruning arguments.
//! Compile with rustc --edition 2021 -O -C overflow-checks=yes verification/upper.rs.

use std::collections::{BTreeMap, BTreeSet};

type Int = i128;
type Mask = u16;
const MAX: usize = 10;
type Vector = [Int; MAX];
type Square = [Vector; MAX];

fn gcd(mut x: Int, mut y: Int) -> Int {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x.abs()
}

fn exact(a: Int, b: Int) -> Int {
    assert_eq!(a % b, 0);
    a / b
}

fn dot(n: usize, x: Mask, y: Mask) -> Int {
    n as Int - 2 * (x ^ y).count_ones() as Int
}

fn sign(x: Mask, j: usize) -> Int {
    1 - 2 * ((x >> j) & 1) as Int
}

/// The boundaries between consecutive columns with different histories.
fn boundaries(x: Mask, n: usize) -> Mask {
    (x ^ (x >> 1)) & ((1 << (n - 1)) - 1)
}

/// Smallest row mask obtainable by permuting columns in each old block.
fn least(mut cuts: Mask, row: Mask, n: usize) -> Mask {
    let mut result = 0;
    let mut base = 1;
    cuts |= 1 << (n - 1);
    while cuts != 0 {
        let end = (cuts & cuts.wrapping_neg()) << 1;
        let ones = (row & (end - base)).count_ones();
        result += ((1 << ones) - 1) * base;
        base = end;
        cuts &= cuts - 1;
    }
    result
}

#[derive(Clone)]
struct Prefix {
    k: usize,
    rows: [Mask; MAX],
    det: Int,    // det(R R^t)
    adj: Square, // adjugate of R R^t
}

impl Prefix {
    fn first(n: usize) -> Self {
        let mut adj = [[0; MAX]; MAX];
        adj[0][0] = 1;
        Self {
            k: 1,
            rows: [0; MAX],
            det: n as Int,
            adj,
        }
    }

    /// Schur complement numerator and the vector needed for bordering.
    fn trial(&self, n: usize, x: Mask) -> (Int, Vector) {
        let mut v = [0; MAX];
        let mut w = [0; MAX];
        for i in 0..self.k {
            v[i] = dot(n, self.rows[i], x);
        }
        let mut det = (n as Int) * self.det;
        for i in 0..self.k {
            for j in 0..self.k {
                w[i] += self.adj[i][j] * v[j];
            }
            det -= v[i] * w[i];
        }
        assert!(det >= 0);
        (det, w)
    }

    fn extend(&self, x: Mask, det: Int, w: Vector) -> Self {
        let mut out = self.clone();
        let k = self.k;
        out.k += 1;
        out.rows[k] = x;
        out.det = det;
        out.adj[k][k] = self.det;
        for i in 0..k {
            out.adj[k][i] = -w[i];
            out.adj[i][k] = -w[i];
            for j in 0..k {
                out.adj[i][j] = exact(det * self.adj[i][j] + w[i] * w[j], self.det);
            }
        }
        out
    }

    /// B = 2 delta H^{-1} where delta = |det H| / 2^(N-1).
    fn scaled_inverse(&self, delta: Int) -> Square {
        let n = self.k;
        let mut b = [[0; MAX]; MAX];
        for j in 0..n {
            for i in 0..n {
                let t: Int = (0..n).map(|k| sign(self.rows[k], j) * self.adj[k][i]).sum();
                b[j][i] = exact(2 * delta * t, self.det);
            }
        }
        // Check a separate defining identity before using these entries.
        for i in 0..n {
            for h in 0..n {
                let v: Int = (0..n).map(|j| sign(self.rows[i], j) * b[j][h]).sum();
                assert_eq!(v, if i == h { 2 * delta } else { 0 });
            }
        }
        b
    }

    /// Verify the actual scale identity M Y = q I on every normalization.
    /// The distinguished column of M is all ones. The other columns are
    /// binary differences from that column in the sign representation.
    fn check_scale(&self, b: &Square, common: Int, q: Int, base: usize) {
        let n = self.k;
        assert_eq!(self.rows[0], 0);
        let mut y = [[0; MAX]; MAX];
        y[base][0] = q;
        for j in 0..n {
            if j == base {
                continue;
            }
            for i in 1..n {
                y[j][i] = exact(-b[j][i] * sign(self.rows[i], base), common);
                y[j][0] -= y[j][i];
            }
        }
        for i in 0..n {
            let row = self.rows[i];
            for k in 0..n {
                let value: Int = (0..n)
                    .filter(|&j| j == base || sign(row, j) != sign(row, base))
                    .map(|j| y[j][k])
                    .sum();
                assert_eq!(value, if i == k { q } else { 0 });
            }
        }
    }

    /// Pick one primitive annihilator of the row lattice of the normalized
    /// binary matrix. Its image has size delta, proving it generates the dual.
    fn generator(&self, delta: Int, b: &Square, base: usize) -> Vec<Int> {
        let n = self.k;
        let mut v = [0; MAX];
        let mut left = delta;
        for p in 2..=delta {
            if left % p != 0 {
                continue;
            }
            let mut primary = 1;
            while left % p == 0 {
                primary *= p;
                left /= p;
            }
            let i = (1..n)
                .find(|&i| (0..n).any(|j| j != base && b[j][i] % p != 0))
                .expect("no primitive column for this prime");
            for j in 0..n {
                if j != base {
                    v[j] = (v[j] + (delta / primary) * b[j][i]).rem_euclid(delta);
                }
            }
        }
        assert_eq!(v.iter().copied().fold(delta, gcd), 1);
        for &row in &self.rows[..n] {
            let value: Int = (0..n)
                .filter(|&j| sign(row, j) != sign(row, base))
                .map(|j| v[j])
                .sum();
            assert_eq!(value % delta, 0);
        }
        (0..n).filter(|&j| j != base).map(|j| v[j]).collect()
    }
}

/// Coordinate flips, permutations and multiplication by a unit.
fn canonical(a: &[Int], delta: Int) -> Vec<Int> {
    (1..delta)
        .filter(|&u| gcd(u, delta) == 1)
        .map(|u| {
            let mut v = a
                .iter()
                .map(|&x| {
                    let r = u * x % delta;
                    r.min(delta - r)
                })
                .collect::<Vec<_>>();
            v.sort_unstable();
            v
        })
        .min()
        .unwrap()
}

struct Search {
    n: usize,    // order of H, one more than the qubit count
    cutoff: Int, // minimum scaled determinant to inspect
    goal: Int,   // lower bound on the Gram determinant
    odd: Vec<Mask>,
    bases: [u64; MAX + 1],
    tails: [u64; MAX + 1],
    counts: BTreeMap<(Int, Int), u64>,
    angles: BTreeSet<(Int, Vec<Int>)>,
}

impl Search {
    fn new(n: usize, cutoff: Int) -> Self {
        let odd = (1..(1 << n) as Mask)
            .filter(|&x| {
                let w = x.count_ones() as usize;
                w >= 2 && w % 2 == 1 && (2 * w < n || (2 * w == n && x & 1 != 0))
            })
            .collect();
        Self {
            n,
            cutoff,
            goal: (cutoff << (n - 1)).pow(2),
            odd,
            bases: [0; MAX + 1],
            tails: [0; MAX + 1],
            counts: BTreeMap::new(),
            angles: BTreeSet::new(),
        }
    }

    /// Examine every completion above the determinant cutoff.
    fn leaf(&mut self, h: &Prefix) {
        assert_eq!(h.k, self.n);
        let abs_det = h.det.isqrt();
        assert_eq!(abs_det * abs_det, h.det);
        let delta = exact(abs_det, 1 << (self.n - 1));
        assert!(delta >= self.cutoff);
        let b = h.scaled_inverse(delta);
        let common = b.iter().flatten().copied().fold(delta, gcd);
        let exponent_bound = exact(delta, common);
        for base in 0..self.n {
            h.check_scale(&b, common, exponent_bound, base);
        }
        *self.counts.entry((delta, exponent_bound)).or_default() += 1;
        // Keep all possible high-order cyclic cases for the affine-span
        // and amplitude tests. Every divisor of a smaller denominator is
        // checked by verification/extremes.py.
        if exponent_bound >= self.cutoff {
            assert_eq!(delta, exponent_bound);
            for base in 0..self.n {
                let a = h.generator(delta, &b, base);
                self.angles.insert((delta, canonical(&a, delta)));
            }
        }
    }

    /// Complete the minority (odd) class. At each node the next row is
    /// the one of largest squared residual, ties broken by its mask.
    fn finish(&mut self, h: &Prefix, candidates: &[Mask]) {
        let n = self.n;
        let left = n - h.k;
        self.tails[h.k] += 1;
        if left == 0 {
            self.leaf(h);
            return;
        }
        let mut options = Vec::new();
        for &x in candidates {
            let (det, w) = h.trial(n, x);
            if det * (n as Int).pow((left - 1) as u32) >= self.goal {
                options.push((det, x, w));
            }
        }
        options.sort_unstable_by_key(|&(det, x, _)| (det, x));
        while options.len() >= left {
            let (det, x, w) = options.pop().unwrap();
            // The remaining projected vectors have length no larger than
            // this one. Apply Hadamard to their projected Gram matrix.
            if det.pow(left as u32) < self.goal * h.det.pow((left - 1) as u32) {
                break;
            }
            let next: Vec<_> = options.iter().map(|&(_, y, _)| y).collect();
            self.finish(&h.extend(x, det, w), &next);
        }
    }

    fn grow(&mut self, h: &Prefix, cuts: Mask, candidates: &[Mask]) {
        let n = self.n;
        self.bases[h.k] += 1;
        if h.k == n {
            self.finish(h, &[]);
            return;
        }
        if n % 2 == 0 && h.k * 2 >= n {
            let odd: Vec<_> = self
                .odd
                .iter()
                .copied()
                .filter(|&x| {
                    h.rows[..h.k].iter().all(|&y| {
                        let d = (x ^ y).count_ones() as usize;
                        2 <= d && d <= n - 2
                    })
                })
                .collect();
            self.finish(h, &odd);
        }
        for (i, &x) in candidates.iter().enumerate() {
            if least(cuts, x, n) != x {
                continue;
            }
            let (det, w) = h.trial(n, x);
            if det * (n as Int).pow((n - h.k - 1) as u32) < self.goal {
                continue;
            }
            let next: Vec<_> = candidates[i + 1..]
                .iter()
                .copied()
                .filter(|&y| {
                    let d = (x ^ y).count_ones() as usize;
                    2 <= d && d <= n - 2 && least(cuts, y, n) >= x
                })
                .collect();
            self.grow(&h.extend(x, det, w), cuts | boundaries(x, n), &next);
        }
    }

    fn run(&mut self) {
        let n = self.n;
        let even: Vec<_> = (1..(1 << n) as Mask)
            .filter(|x| {
                let w = x.count_ones() as usize;
                w % 2 == 0 && w <= n - 2 && (n % 2 == 1 || 2 * w <= n)
            })
            .collect();
        self.grow(&Prefix::first(n), 0, &even);
        println!("n={} cutoff={}", n - 1, self.cutoff);
        println!("  even prefixes {:?}", &self.bases[1..=n]);
        println!("  suffix nodes {:?}", &self.tails[1..=n]);
        for (&(delta, bound), &count) in &self.counts {
            println!("  delta={delta} denominator={bound} leaves={count}");
        }
        for (delta, v) in &self.angles {
            println!("  angle {delta} {v:?}");
        }
    }
}

fn main() {
    for (n, cutoff) in [(8, 17), (9, 37), (10, 99)] {
        Search::new(n, cutoff).run();
    }
}
