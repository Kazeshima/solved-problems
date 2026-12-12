// Weighted common-triple certificate for eight proposers.
// Each u128 half represents all subsets of rows 0,...,6 for
// a fixed inclusion bit of row 7. No crate dependencies.
use std::env;
use std::fs;

const N: usize = 8;
type Row = [usize; N];
type Lists = [[usize; 3]; N];
type Rank = [Row; 3];
type Bits = [u128; N];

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

fn membership(top: bool) -> Bits {
    std::array::from_fn(|p| {
        if p == 7 {
            if top {
                u128::MAX
            } else {
                0
            }
        } else {
            (0usize..128).fold(0, |acc, s| {
                if s & (1 << p) == 0 {
                    acc
                } else {
                    acc | (1 << s)
                }
            })
        }
    })
}

fn close(first: &Bits, bidders: &[Row; 3], lengths: &[usize; 3], order: &Lists) -> (Bits, Bits) {
    let mut second = [0u128; N];
    let mut third = [0u128; N];
    loop {
        let mut next = [0u128; N];
        let mut last = [0u128; N];
        let mut top = [0u128; 3];
        for i in 0..N {
            top[order[i][2]] |= third[i];
        }
        for r in 0..3 {
            let mut better = top[r];
            for j in (0..lengths[r]).rev() {
                let t = bidders[r][j];
                if t < N {
                    next[t] = better & first[t];
                    better |= first[t];
                } else {
                    let i = t - N;
                    last[i] = better & second[i];
                    better |= second[i];
                }
            }
        }
        if next == second && last == third {
            return (next, last);
        }
        second = next;
        third = last;
    }
}

fn weighted(order: &Lists, rank: &Rank, first: &[Bits; 2], weights: &[usize; 256]) -> usize {
    let mut bidders = [[0; N]; 3];
    let mut lengths = [0; 3];
    for i in 0..N {
        for k in 0..2 {
            let r = order[i][k];
            bidders[r][rank[r][i] - 1] = i + k * N;
            lengths[r] += 1;
        }
    }
    let mut products = [1u16; 256];
    for half in 0..2 {
        let (second, third) = close(&first[half], &bidders, &lengths, order);
        for i in 0..N {
            if i == 7 && half == 0 {
                continue;
            }
            let shift = if i == 7 { 0 } else { 1 << i };
            let start = if i == 7 { 0 } else { 128 * half };
            let mask = if i == 7 { u128::MAX } else { !first[half][i] };
            let mut two = ((second[i] ^ third[i]) >> shift) & mask;
            let mut three = (third[i] >> shift) & mask;
            while two != 0 {
                products[start + two.trailing_zeros() as usize] *= 2;
                two &= two - 1;
            }
            while three != 0 {
                products[start + three.trailing_zeros() as usize] *= 3;
                three &= three - 1;
            }
        }
    }
    let value: usize = products
        .iter()
        .zip(weights.iter())
        .map(|(&w, &b)| w as usize * b)
        .sum();
    value
}

fn block(sizes: [usize; 3], first: &[Bits; 2], weights: &[usize; 256]) -> (usize, usize, usize) {
    let [a, b, _] = sizes;
    let (mut count, mut best, mut ties) = (0, 0, 0);
    for mask in 0usize..256 {
        let order: Lists = std::array::from_fn(|i| {
            let f = usize::from(i >= a) + usize::from(i >= a + b);
            let s = (f + 1 + ((mask >> i) & 1)) % 3;
            [f, s, 3 - f - s]
        });
        let rows: [Vec<Row>; 3] = std::array::from_fn(|r| rankings(&order, N, r));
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
                    count += 1;
                    let value = weighted(&order, &[u, v, w], first, weights);
                    if value > best {
                        best = value;
                        ties = 0;
                    }
                    if value == best {
                        ties += 1;
                    }
                }
            }
        }
    }
    (count, best, ties)
}

fn main() {
    let first = [membership(false), membership(true)];
    let weights = std::array::from_fn(|k| [1, 1, 1, 1, 2, 5, 15, 52, 203][k.count_ones() as usize]);
    let (mut total, mut maximum) = (0, 0);
    let print = env::args().nth(1).as_deref() == Some("--table");
    let mut output = String::from("a\tb\tc\tprofiles\tmaximum\tmaximizers\n");
    if print {
        print!("{output}");
    }
    for a in (1usize..=N).rev() {
        for b in 0usize..=a.min(N - a) {
            let c = N - a - b;
            if c > b {
                continue;
            }
            let (count, best, ties) = block([a, b, c], &first, &weights);
            let line = format!("{a}\t{b}\t{c}\t{count}\t{best}\t{ties}\n");
            if print {
                print!("{line}");
            }
            output.push_str(&line);
            maximum = maximum.max(best);
            total += count;
        }
    }
    assert_eq!(total, 194394240);
    assert_eq!(maximum, 35764);
    if !print {
        let expected = fs::read_to_string("eight.tsv").expect("read eight.tsv");
        assert_eq!(output, expected.replace("\r\n", "\n"));
        println!("Parallel closure verified {total} normalized common-triple profiles, maximum {maximum}.");
    }
}
