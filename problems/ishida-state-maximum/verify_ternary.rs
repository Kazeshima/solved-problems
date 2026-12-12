// Exact three-receiver certificate, first verifier.
//
// Compile with rustc --edition=2021 -O verify_ternary.rs. No crates.
// Enumerate all second choices after ordering each initial group by
// its receiver's ranking. Explore all schedules from the empty state.
// The comparison program check_ternary.py uses a different symmetry
// convention and counts capped grids by simultaneous Boolean closure.

use std::{env, fs};

const N: usize = 6;
type Row = [usize; N];
type Rank = [Row; 3];
type Lists = [[usize; 3]; N];

#[derive(Clone, Copy)]
struct State {
    count: Row,
    winner: [usize; 3],
    free: usize,
    groups: usize,
    third: usize,
    outside: usize,
}

struct Search {
    order: Lists,
    rank: Rank,
    groups: usize,
    marks: [usize; 1 << (2 * N)],
    epoch: usize,
    missing: Row,
    outsiders: [usize; 1 << N],
    details: bool,
    split: bool,
}

impl Search {
    fn visit(&mut self, state: State, key: usize) -> usize {
        self.marks[key] = self.epoch;
        let mut total = usize::from(state.groups == self.groups);
        if self.details && total == 1 {
            for i in 0..N {
                if state.third & (1 << i) == 0 {
                    self.missing[i] += 1;
                }
            }
            if self.split {
                self.outsiders[state.outside] += 1;
            }
        }
        let mut choices = state.free;
        while choices != 0 {
            let i = choices.trailing_zeros() as usize;
            choices &= choices - 1;
            if state.count[i] == 3 {
                continue;
            }
            let next_key = key + (1 << (2 * i));
            if self.marks[next_key] == self.epoch {
                continue;
            }
            let r = self.order[i][state.count[i]];
            let old = state.winner[r];
            let mut next = state;
            next.count[i] += 1;
            if next.count[i] == 3 {
                next.third |= 1 << i;
            }
            if r == 2 {
                next.outside |= 1 << i;
            }
            next.groups |= 1 << self.order[i][0];
            if old == N || self.rank[r][i] > self.rank[r][old] {
                next.winner[r] = i;
                next.free ^= 1 << i;
                if old != N {
                    next.free |= 1 << old;
                }
            }
            total += self.visit(next, next_key);
        }
        total
    }

    fn count(&mut self, n: usize) -> usize {
        self.epoch += 1;
        self.missing.fill(0);
        self.outsiders.fill(0);
        self.visit(
            State {
                count: [0; N],
                winner: [N; 3],
                free: (1 << n) - 1,
                groups: 0,
                third: 0,
                outside: 0,
            },
            0,
        )
    }
}

// Larger scores win. Put all third offers on top. The relative order
// among them cannot affect whether another offer can be made.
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

fn block(a: usize, b: usize, c: usize, output: &mut String) {
    let n = a + b + c;
    let mut search = Search {
        order: [[0; 3]; N],
        rank: [[0; N]; 3],
        groups: if c == 0 { 3 } else { 7 },
        marks: [0; 1 << (2 * N)],
        epoch: 0,
        missing: [0; N],
        outsiders: [0; 1 << N],
        details: false,
        split: false,
    };
    let mut table = [[(0usize, 0usize, 0usize, 0usize); N + 1]; N + 1];
    for mask in 0usize..(1 << n) {
        let (mut x, mut y) = (0, 0);
        for i in 0..n {
            let first = usize::from(i >= a) + usize::from(i >= a + b);
            let second = (first + 1 + ((mask >> i) & 1)) % 3;
            search.order[i] = [first, second, 3 - first - second];
            if c == 0 && second == 2 {
                if first == 0 {
                    x += 1;
                } else {
                    y += 1;
                }
            }
        }
        search.details = n == N && c == 0 && x + y > 0;
        search.split = (a, b, x, y) == (3, 3, 1, 1);
        let rows: [Vec<Row>; 3] = std::array::from_fn(|r| rankings(&search.order, n, r));
        for &u in &rows[0] {
            for &v in &rows[1] {
                for &w in &rows[2] {
                    search.rank = [u, v, w];
                    let total = search.count(n);
                    table[x][y].0 += 1;
                    table[x][y].1 = table[x][y].1.max(total);
                    if search.details {
                        // One proposer who names the merged receiver
                        // second is unable to offer to the other first
                        // receiver in this phase.
                        for i in 0..n {
                            if search.order[i][1] == 2 {
                                table[x][y].2 = table[x][y].2.max(search.missing[i]);
                            }
                        }
                    }
                    if search.split {
                        // If the original outside destinations differ,
                        // proposals to receiver 2 can come from only one
                        // side of a fixed nontrivial cut. Tabulate subset
                        // sums for all such cuts at once.
                        let mut sums = search.outsiders;
                        for bit in 0..N {
                            for mask in 0..(1 << N) {
                                if mask & (1 << bit) != 0 {
                                    sums[mask] += sums[mask ^ (1 << bit)];
                                }
                            }
                        }
                        let all = (1 << N) - 1;
                        for mask in 1..all {
                            let allowed = sums[mask] + sums[all ^ mask] - sums[0];
                            table[x][y].3 = table[x][y].3.max(allowed);
                        }
                    }
                }
            }
        }
    }
    for (x, row) in table.iter().enumerate() {
        for (y, &(profiles, best, missing, split)) in row.iter().enumerate() {
            if profiles != 0 {
                output.push_str(&format!(
                    "{a}\t{b}\t{c}\t{x}\t{y}\t{profiles}\t{best}\t{missing}\t{split}\n"
                ));
            }
        }
    }
}

fn main() {
    let mut output = String::from("a\tb\tc\tx\ty\tprofiles\tmaximum\tmissing\tsplit\n");
    for n in 2..=N {
        for a in 1..n {
            for b in 1..=a.min(n - a) {
                let c = n - a - b;
                if c <= b {
                    block(a, b, c, &mut output);
                }
            }
        }
    }
    if env::args().nth(1).as_deref() == Some("--table") {
        print!("{output}");
    } else {
        let target = fs::read_to_string("ternary.tsv").expect("read ternary.tsv");
        assert_eq!(output, target.replace("\r\n", "\n"));
        println!(
            "Direct schedule search verified all {} rows.",
            output.lines().count() - 1
        );
    }
}
