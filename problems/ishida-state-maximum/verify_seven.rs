// Seven-person upper certificate. No external crates or file inputs.
// Compile with rustc --edition=2021 -O -Dwarnings verify_seven.rs.
//
// Bit s of a u128 refers to the restricted run on proposer subset s.
// The ternary engine closes the set of events under the next-offer rule.
// The four-receiver engine uses the same fixed point with a fourth round.
// The paper explains why every market is covered by the cases below.

#[cfg(serial_check)]
mod serial_check;

type Row = [usize; 7];
type Lists = [[usize; 3]; 7];
type Rank = [Row; 3];
type Bits = [u128; 7];
const N: usize = 7;
const TARGET: usize = 6037;
const SINGLE: [usize; 7] = [1, 2, 5, 15, 51, 187, 731];
const HIGH: [usize; 8] = [2320, 2556, 2792, 3028, 3200, 3274, 3274, 3274];

fn members() -> Bits {
    std::array::from_fn(|p| {
        (0usize..128).fold(0, |acc, s| {
            if s & (1 << p) == 0 {
                acc
            } else {
                acc | (1 << s)
            }
        })
    })
}

// At receiver r the initial bidders are in label order. Enumerate
// all interleavings with the second bidders. Third offers outrank both.
fn rankings(order: &Lists, n: usize, r: usize) -> Vec<Row> {
    fn extend(order: &Lists, r: usize, left: usize, mut row: Row, out: &mut Vec<Row>) {
        if left == 0 {
            out.push(row);
            return;
        }
        let mut candidates = left;
        let mut used_first = false;
        while candidates != 0 {
            let p = candidates.trailing_zeros() as usize;
            candidates &= candidates - 1;
            if order[p][0] == r {
                if used_first {
                    continue;
                }
                used_first = true;
            }
            row[p] = left.count_ones() as usize;
            extend(order, r, left ^ (1 << p), row, out);
        }
    }

    let mut row = [0; N];
    let mut left = 0;
    for i in 0..n {
        if order[i][2] == r {
            row[i] = N + 1 + i;
        } else {
            left |= 1 << i;
        }
    }
    let mut out = Vec::new();
    extend(order, r, left, row, &mut out);
    out
}

struct Ternary {
    order: Lists,
    rank: Rank,
    groups: Row,
    group_count: usize,
    first: Bits,
    bidders: [Row; 3],
    lengths: [usize; 3],
}

struct Totals {
    common: usize, // Weighted bound for a common initial triple
    mixed: usize,  // All nonempty initial groups represented
    active: usize, // Rows that reach receiver 2, for two initial groups
}

impl Ternary {
    fn new(order: Lists, rank: Rank, sizes: [usize; 3], first: Bits) -> Self {
        let mut bidders = [[0; 7]; 3];
        let mut lengths = [0; 3];
        let mut groups = [0; 7];
        for i in 0..7 {
            groups[order[i][0]] |= 1 << i;
            for k in 0..2 {
                let r = order[i][k];
                bidders[r][rank[r][i] - 1] = i + k * 7;
                lengths[r] += 1;
            }
        }
        let group_count = sizes.iter().filter(|&&s| s != 0).count();
        Ternary {
            order,
            rank,
            groups,
            group_count,
            first,
            bidders,
            lengths,
        }
    }

    fn count(&self, caps: Row, full: bool) -> Totals {
        let mut second = [0u128; 7];
        let mut third = [0u128; 7];
        loop {
            let mut next = [0u128; 7];
            let mut last = [0u128; 7];
            let mut top = [0u128; 3];
            for i in 0..7 {
                top[self.order[i][2]] |= third[i];
            }
            for r in 0..3 {
                let mut better = top[r];
                for j in (0..self.lengths[r]).rev() {
                    let i = self.bidders[r][j];
                    if i < 7 {
                        if caps[i] >= 2 {
                            next[i] = better & self.first[i];
                        }
                        better |= self.first[i];
                    } else {
                        let p = i - 7;
                        if caps[p] >= 3 {
                            last[p] = better & second[p];
                        }
                        better |= second[p];
                    }
                }
            }
            if next == second && last == third {
                break;
            }
            second = next;
            third = last;
        }

        // Width for row i outside the inactive set K is the trial
        // count in K+i. Index bits of K+i by K using a right shift.
        let mut widths = [[1usize; 128]; 3];
        let mut active = 0usize;
        for i in 0..7 {
            let r = self.order[i][0];
            let bit = 1 << i;
            let mut two = ((second[i] ^ third[i]) >> bit) & !self.first[i];
            let mut three = (third[i] >> bit) & !self.first[i];
            while two != 0 {
                widths[r][two.trailing_zeros() as usize] *= 2;
                two &= two - 1;
            }
            while three != 0 {
                widths[r][three.trailing_zeros() as usize] *= 3;
                three &= three - 1;
            }
            let outside = if self.order[i][1] == 2 {
                second[i]
            } else {
                third[i]
            };
            if outside >> 127 != 0 {
                active |= bit;
            }
        }

        let mut mixed = 0;
        let mut common = 0;
        for k in 0usize..128 {
            let mut product = 1;
            for r in 0..self.group_count {
                // A group absent from K must use a nonzero counter.
                product *= widths[r][k] - usize::from(k & self.groups[r] == 0);
            }
            mixed += product;
            if full {
                let choices = widths[0][k] * widths[1][k] * widths[2][k];
                let weight = [1, 1, 1, 1, 2, 5, 15, 52][k.count_ones() as usize];
                common += choices * weight;
            }
        }
        let result = Totals {
            mixed,
            common,
            active,
        };
        #[cfg(serial_check)]
        serial_check::ternary(self, caps, full, &result);
        result
    }

    // Only the specified rows may use the merged receiver.
    fn side(&self, side: usize, missing: usize) -> usize {
        let caps = std::array::from_fn(|i| {
            if side & (1 << i) != 0 {
                3 - ((missing >> i) & 1)
            } else if self.order[i][1] == 2 {
                1
            } else {
                2
            }
        });
        self.count(caps, false).mixed
    }
}

// Sum of the three high-occupancy moment estimates and the unique
// final history. Labels are immaterial except for group and row type.
fn pair_high(a: usize, x: usize, y: usize, z: usize, w: usize) -> usize {
    let aa = (1 << a) - 1;
    let bb = 127 ^ aa;
    let xx = (1 << x) - 1;
    let yy = ((1 << y) - 1) << a;
    let zz = (1 << z) - 1;
    let ww = ((1 << w) - 1) << a;
    let mut layer = [0usize; 8];
    for s in 1usize..128 {
        let k = s.count_ones() as usize;
        if k < 5 {
            continue;
        }
        let t = (8 - k) as u32;
        // First receiver of group A and first receiver of group B.
        let u = if s & aa == 0 {
            0
        } else if s & bb == 0 {
            1
        } else if s & ww != 0 {
            k - 1
        } else if s & yy != 0 {
            3
        } else {
            2
        };
        let v = if s & bb == 0 {
            0
        } else if s & aa == 0 {
            1
        } else if s & zz != 0 {
            k - 1
        } else if s & xx != 0 {
            3
        } else {
            2
        };
        let remaining = k - 1 - usize::from(u > 0) - usize::from(v > 0);
        layer[k] += u.pow(t) + v.pow(t) + remaining * (k - 1).pow(t) + k.pow(t);
    }
    layer[5] / 3 + layer[6] / 2 + layer[7] + 1
}

// After normalization there are 16 extremal leading triples. Here
// the third offers have been promoted. Their internal order is free.
fn check_optimum(t: &Ternary, active: usize) {
    assert_eq!(active, 127);
    assert_eq!(
        t.order,
        [
            [0, 2, 1],
            [0, 2, 1],
            [0, 1, 2],
            [0, 1, 2],
            [1, 2, 0],
            [1, 2, 0],
            [1, 0, 2]
        ]
    );
    let lower: [Vec<usize>; 3] = std::array::from_fn(|r| {
        let mut bidders: Vec<usize> = (0..7).filter(|&p| t.order[p][2] != r).collect();
        bidders.sort_by_key(|&p| std::cmp::Reverse(t.rank[r][p]));
        bidders
    });
    assert_eq!(lower[0], [6, 0, 1, 2, 3]);
    assert!(lower[1] == [2, 3, 4, 5, 6] || lower[1] == [3, 2, 4, 5, 6]);
    assert!([4, 5].contains(&lower[2][0]));
    assert!([0, 1].contains(&lower[2][1]));
}

#[derive(Default)]
struct Audit {
    profiles: usize,
    optimal: usize,
    common: usize,
    missing: usize,
    splits: usize,
    fours: usize,
    largest_four: usize,
}

// Every split surviving the previous bound has just one exceptional
// row d. The set {0,1,2,3} contains every row's actual first three
// receivers. Complete the rows and promote fourth proposals. Here
// pos[i][r] is zero-based and pref[r] is in best-to-worst order.
fn four_count(pos: &[[usize; 4]; 7], pref: &[Row; 4], first: Bits) -> usize {
    let mut visit = [[0u128; 7]; 4];
    visit[0] = first;
    loop {
        let mut changed = false;
        for r in 0..4 {
            let mut seen = 0u128;
            for &i in &pref[r] {
                let t = pos[i][r];
                if t < 3 {
                    let allowed = seen & visit[t][i];
                    if visit[t + 1][i] != allowed {
                        visit[t + 1][i] = allowed;
                        changed = true;
                    }
                }
                seen |= visit[t][i];
            }
        }
        if !changed {
            break;
        }
    }
    let mut sizes = [1usize; 128];
    for i in 0..7 {
        let bit = 1 << i;
        for t in (1..=3).rev() {
            let mut set = (visit[t][i] >> bit) & !first[i];
            if t < 3 {
                set &= !(visit[t + 1][i] >> bit);
            }
            while set != 0 {
                sizes[set.trailing_zeros() as usize] *= t + 1;
                set &= set - 1;
            }
        }
    }
    let result = sizes.iter().sum();
    #[cfg(serial_check)]
    serial_check::four(pos, pref, result);
    result
}

fn permutations(left: usize, mut row: Row, out: &mut Vec<Row>) {
    if left == 0 {
        out.push(row);
        return;
    }
    let t = 7 - left.count_ones() as usize;
    let mut mask = left;
    while mask != 0 {
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        row[t] = i;
        permutations(left ^ (1 << i), row, out);
    }
}

fn four_refinement(t: &Ternary, cut: usize, perms: &[Row], audit: &mut Audit) {
    // All cuts of the actual first-outside colour classes would pass.
    // Once every surviving cut has a singleton side, there can be
    // only two colours. Both classes here are monochromatic.
    assert_eq!(t.count([3; 7], false).active, 127);
    let single = if cut.count_ones() == 1 {
        cut
    } else {
        127 ^ cut
    };
    assert_eq!(single.count_ones(), 1);
    let d = single.trailing_zeros() as usize;
    assert_eq!(t.order[d][2], 2);
    audit.splits += 1;
    let mut pos = [[0usize; 4]; 7];
    for i in 0..7 {
        for j in 0..3 {
            pos[i][t.order[i][j]] = j;
        }
        pos[i][3] = 3;
    }
    pos[d].swap(2, 3);

    // Keep every comparison among the original first and second
    // offers. Undo the promotion of third offers by interleaving them
    // in every possible order. At 2, row d is a new fourth offer.
    // At 3, all rows except d make fourth offers.
    let orders: [Vec<Row>; 4] = std::array::from_fn(|r| {
        if r == 3 {
            let mut row = [0, 1, 2, 3, 4, 5, 6];
            row.swap(d, 6);
            return vec![row];
        }
        perms
            .iter()
            .copied()
            .filter(|row| {
                if r == 2 && row[0] != d {
                    return false;
                }
                let mut last = usize::MAX;
                for &p in row {
                    if pos[p][r] >= 2 {
                        continue;
                    }
                    let rank = t.rank[r][p];
                    if rank >= last {
                        return false;
                    }
                    last = rank;
                }
                true
            })
            .collect()
    });
    assert!(orders.iter().all(|v| !v.is_empty()));
    for &a in &orders[0] {
        for &b in &orders[1] {
            for &c in &orders[2] {
                let count = four_count(&pos, &[a, b, c, orders[3][0]], t.first);
                audit.fours += 1;
                audit.largest_four = audit.largest_four.max(count);
                assert!(count + 563 + 43 + 1 < TARGET);
            }
        }
    }
}

struct Case {
    sizes: [usize; 3],
    other: usize,
    allowed: usize,
    above: [usize; 128],
}

impl Case {
    fn new(sizes: [usize; 3], order: &Lists) -> Self {
        let [a, b, c] = sizes;
        let mut allowed = 0usize;
        for i in 0..7 {
            if c > 0 || order[i][1] == 2 {
                allowed |= 1 << i;
            }
        }
        let other = if c > 0 {
            // One- and two-group contributions. The arithmetic in
            // check_counts.py reproduces these four inequalities.
            match (a, b, c) {
                (5, 1, 1) => 1389,
                (4, 2, 1) => 990,
                (3, 3, 1) => 948,
                (3, 2, 2) => 368,
                _ => unreachable!(),
            }
        } else if b > 0 {
            SINGLE[a] + SINGLE[b] - 1
        } else {
            0
        };
        let group = (1 << a) - 1;
        let x = (allowed & group).count_ones() as usize;
        let y = allowed.count_ones() as usize - x;
        let mut above = [0; 128];
        for s in 0usize..128 {
            if s & allowed != s {
                continue;
            }
            let z = (s & group).count_ones() as usize;
            let w = s.count_ones() as usize - z;
            above[s] = if c > 0 {
                HIGH[z + w]
            } else {
                pair_high(a, x, y, z, w)
            };
        }
        for u in 0usize..128 {
            assert!(above[u] <= above[allowed]);
        }
        Case {
            sizes,
            other,
            allowed,
            above,
        }
    }

    fn verify(&self, t: &Ternary, perms: &[Row], audit: &mut Audit) {
        let [_, b, c] = self.sizes;
        let full = t.count([3; 7], true);
        audit.profiles += 1;
        audit.common = audit.common.max(full.common);
        assert!(full.common <= TARGET);
        if full.common == TARGET {
            check_optimum(t, full.active);
            audit.optimal += 1;
        }

        if b == 0 || self.allowed == 0 {
            return;
        }
        // For all cases not reduced to a common triple, certify strictness.
        let base = TARGET - 1 - self.other;
        let high = self.above[self.allowed];
        if full.mixed + high <= base {
            return;
        }

        // Two initial groups with no missing opposing receiver.
        // Each nonvacuous cut separates possible outside destinations.
        // If all active rows have one colour, a common triple suffices.
        if c == 0 && full.mixed + self.above[0] > base {
            let overlap = t.side(0, 0);
            for cut in 1usize..64 {
                if cut & full.active == 0 || cut & full.active == full.active {
                    continue;
                }
                let bound = t.side(cut, 0) + t.side(127 ^ cut, 0) - overlap;
                if bound + self.above[0] > base {
                    four_refinement(t, cut, perms, audit);
                }
            }
        }

        // Each set s of shortened rows gives a cap vector. Its count
        // is at most that of any subset of s. Propagate these bounds
        // to skip the fixed point only when every extension is safe.
        let mut upper = [0; 128];
        upper[0] = full.mixed;
        for s in 1usize..128 {
            if s & self.allowed != s {
                continue;
            }
            let mut bound = full.mixed;
            let mut left = s;
            while left != 0 {
                let bit = 1 << left.trailing_zeros();
                bound = bound.min(upper[s ^ bit]);
                left &= left - 1;
            }
            upper[s] = bound;
            if bound + high <= base {
                continue;
            }
            let caps = std::array::from_fn(|i| 3 - ((s >> i) & 1));
            let value = t.count(caps, false).mixed;
            upper[s] = value;
            if value + self.above[s] <= base {
                continue;
            }

            // Remaining cases have two initial groups and exactly one
            // shortened row. If every outside colour is the same, all
            // but that one row have a common triple. Otherwise test all
            // binary cuts. The cap intersection is the empty colour set.
            assert_eq!(c, 0);
            assert_eq!(s.count_ones(), 1);
            audit.missing += 1;
            assert!(value + HIGH[1] <= base);
            let overlap = t.side(0, s);
            for cut in 1usize..64 {
                let split = t.side(cut, s) + t.side(127 ^ cut, s) - overlap;
                assert!(split + self.above[s] <= base);
            }
        }
    }
}

fn block(sizes: [usize; 3], first: Bits, perms: &[Row]) -> Audit {
    let [a, b, _] = sizes;
    let mut audit = Audit::default();
    for mask in 0usize..128 {
        let order: Lists = std::array::from_fn(|i| {
            let f = usize::from(i >= a) + usize::from(i >= a + b);
            let s = (f + 1 + ((mask >> i) & 1)) % 3;
            [f, s, 3 - f - s]
        });
        let case = Case::new(sizes, &order);
        let rows: [Vec<Row>; 3] = std::array::from_fn(|r| rankings(&order, 7, r));
        // Each bidder ranking is a permutation modulo the sorted
        // initial group. Check its expected multiplicity and uniqueness.
        for r in 0..3 {
            let bidders = order.iter().filter(|row| row[2] != r).count();
            let expected: usize = ((sizes[r] + 1)..=bidders).product();
            assert_eq!(rows[r].len(), expected);
            let unique: std::collections::BTreeSet<_> = rows[r].iter().collect();
            assert_eq!(unique.len(), expected);
        }
        for &u in &rows[0] {
            for &v in &rows[1] {
                for &w in &rows[2] {
                    let t = Ternary::new(order, [u, v, w], sizes, first);
                    case.verify(&t, perms, &mut audit);
                }
            }
        }
    }
    audit
}

fn main() {
    let mut perms = Vec::new();
    permutations(127, [0; 7], &mut perms);
    assert_eq!(perms.len(), 5040);
    let mut count = 0;
    let mut optimal = 0;
    for a in 1usize..=7 {
        for b in 0usize..=a.min(7 - a) {
            let c = 7 - a - b;
            if c > b {
                continue;
            }
            let audit = block([a, b, c], members(), &perms);
            count += audit.profiles;
            optimal += audit.optimal;
            println!(
                "{} {} {}   {}  {}  {}  {}  {}  {}",
                a,
                b,
                c,
                audit.profiles,
                audit.common,
                audit.missing,
                audit.splits,
                audit.fours,
                audit.largest_four
            );
        }
    }
    assert_eq!(count, 8570880);
    assert_eq!(optimal, 16);
    println!("Verified {optimal} optimal normalized triples.");
}
