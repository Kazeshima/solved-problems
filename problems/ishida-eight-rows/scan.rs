//! Capped preference tables and simultaneous two-group colour tests.
//!
//! The unit of enumeration is a priority order at each receiver,
//! after final offers have been promoted. A row is identified by its
//! order among first bidders in its group. The two 128-bit halves
//! carry the 256 possible restricted sets of proposers.
//!
//! "caps small" covers sizes 2..7, "caps pairs" the size-eight pairs,
//! "caps triples" the size-eight triples. "caps 431" is an example of
//! selecting one partition. "joint" reads eight capped words per line,
//! with one-based receiver labels, and filters by occupied colours.

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

const N: usize = 8;
const EVENTS: usize = 3 * N;
type Restrictions = [u128; EVENTS];
type Row = [usize; N];
type Orders = [Row; N];
type Lists = [Vec<Row>; N];

#[derive(Default, Clone, Copy)]
struct Stats {
    profiles: u64,
    all: usize,
    coloured: usize,
}

#[derive(Clone, Copy, Default)]
struct Profile {
    n: usize,
    len: Row,
    word: [[usize; 3]; N],
}

type Key = [u8; 15];
type Table = BTreeMap<Key, Stats>;

impl Profile {
    fn new(g: [usize; 3]) -> Self {
        let n = g.iter().sum();
        let mut v = Self {
            n,
            ..Self::default()
        };
        for i in 0..n {
            v.word[i][0] = usize::from(i >= g[0]) + usize::from(i >= g[0] + g[1]);
        }
        v
    }

    // t=0 is length one. Odd t is a clockwise second offer,
    // positive even t a counterclockwise one.
    fn assign(&mut self, i: usize, t: usize) {
        let a = self.word[i][0];
        let b = (a + 1 + (t + 1) % 2) % 3;
        self.len[i] = 1 + (t + 1) / 2;
        self.word[i] = [a, b, 3 - a - b];
    }

    fn from_words(words: &[u16]) -> Self {
        assert_eq!(words.len(), N);
        let mut v = Self {
            n: N,
            ..Self::default()
        };
        for (i, &w) in words.iter().enumerate() {
            for ch in w.to_string().bytes() {
                assert!(ch >= b'1' && ch <= b'8');
                let r = (ch - b'1') as usize;
                assert!(!v.word[i][..v.len[i]].contains(&r));
                v.word[i][v.len[i]] = r;
                v.len[i] += 1;
            }
            assert!(v.word[i][0] < 2 && v.len[i] >= 2);
            if v.len[i] == 2 {
                assert!(v.word[i][1] >= 2);
            } else {
                assert!(v.word[i].contains(&0) && v.word[i].contains(&1));
            }
        }
        v
    }
}

fn factorial(n: usize) -> usize {
    (1..=n).product()
}

// List priority permutations of all non-final offers to one
// receiver. Initially placed labels have increasing relative order.
fn orders(bits: usize) -> Vec<Row> {
    fn rec(out: &mut Vec<Row>, mut row: Row, pos: usize, bits: usize) {
        if bits == 0 {
            out.push(row);
            return;
        }
        let initials = bits & ((1 << N) - 1);
        let mut next = bits ^ initials;
        next |= initials & initials.wrapping_neg();
        while next != 0 {
            let flag = next & next.wrapping_neg();
            next ^= flag;
            row[pos] = flag.trailing_zeros() as usize;
            rec(out, row, pos + 1, bits ^ flag);
        }
    }
    let mut out = Vec::new();
    rec(&mut out, [0; N], 0, bits);
    let num = bits.count_ones() as usize;
    let first = (bits & ((1 << N) - 1)).count_ones() as usize;
    assert_eq!(out.len(), factorial(num) / factorial(first));
    out
}

struct Schedule {
    n: usize,
    receivers: usize,
    group: [usize; 3],
    end: Orders,   // indices of final offers by receiver
    promoted: Row, // number of such offers
    pending: Row,  // number of other offers
}

impl Schedule {
    fn prepare(v: &Profile) -> (Self, Lists) {
        let mut h = Self {
            n: v.n,
            receivers: 0,
            group: [0; 3],
            end: [[0; N]; N],
            promoted: [0; N],
            pending: [0; N],
        };
        let mut bids = [0usize; N];
        for i in 0..v.n {
            h.group[v.word[i][0]] |= 1 << i;
            for j in 0..v.len[i] {
                let r = v.word[i][j];
                h.receivers = h.receivers.max(r + 1);
                let e = i + j * N;
                if j + 1 == v.len[i] {
                    h.end[r][h.promoted[r]] = e;
                    h.promoted[r] += 1;
                } else {
                    bids[r] |= 1 << e;
                    h.pending[r] += 1;
                }
            }
        }
        let lists = std::array::from_fn(|r| {
            if r < h.receivers {
                orders(bids[r])
            } else {
                Vec::new()
            }
        });
        (h, lists)
    }

    // Least closure of rejection implications. Each set bit in z[e]
    // records a restriction on which the offer e occurs.
    #[inline(always)]
    fn close(&self, first: &Restrictions, priority: &Orders) -> Restrictions {
        let mut z = *first;
        loop {
            let mut changed = false;
            for r in 0..self.receivers {
                let mut better = 0;
                for j in 0..self.promoted[r] {
                    better |= z[self.end[r][j]];
                }
                for j in 0..self.pending[r] {
                    let e = priority[r][j];
                    let next = better & z[e];
                    better |= z[e];
                    changed |= next != z[e + N];
                    z[e + N] = next;
                }
            }
            if !changed {
                return z;
            }
        }
    }

    #[inline(always)]
    fn used(&self, r: usize, z: &Restrictions, priority: &Orders) -> u128 {
        let mut seen = 0;
        for j in 0..self.promoted[r] {
            seen |= z[self.end[r][j]];
        }
        for j in 0..self.pending[r] {
            seen |= z[priority[r][j]];
        }
        seen
    }

    // G=2 or 3 nonempty groups. Joint tests use G=2 and any number
    // of colours. In that case compute only the count with at most
    // one colour occupied. Otherwise return also the number of grids
    // (with multiplicity) that use the third receiver in a pair.
    #[inline(always)]
    fn evaluate<const G: usize, const JOINT: bool>(
        &self,
        first: &[Restrictions; 2],
        priority: &Orders,
        stats: &mut Stats,
    ) {
        let z = [
            self.close(&first[0], priority),
            if self.n == N {
                self.close(&first[1], priority)
            } else {
                [0; EVENTS]
            },
        ];
        let mut total = 0;
        let mut colour = 0;
        let len = 128.min(1 << self.n);
        for half in 0..if self.n == N { 2 } else { 1 } {
            let mut ok = u128::MAX;
            let mut any = 0;
            if G == 2 {
                for r in 2..self.receivers {
                    let active = self.used(r, &z[half], priority);
                    ok &= !(any & active);
                    any |= active;
                }
            }
            let mut width = [[1u16; 128]; G];
            for g in 0..G {
                let mut todo = self.group[g];
                while todo != 0 {
                    let i = todo.trailing_zeros() as usize;
                    todo &= todo - 1;
                    if i == 7 && half == 1 {
                        continue;
                    }
                    // For a mask K without row i read the restricted
                    // run at K+i. Row 7 crosses to the upper half.
                    let shift = if i == 7 { 0 } else { 1 << i };
                    let source = if i == 7 { 1 } else { half };
                    let outside = !first[half][i] & ok;
                    let mut two = ((z[source][i + N] ^ z[source][i + 2 * N]) >> shift) & outside;
                    let mut three = (z[source][i + 2 * N] >> shift) & outside;
                    while two != 0 {
                        width[g][two.trailing_zeros() as usize] *= 2;
                        two &= two - 1;
                    }
                    while three != 0 {
                        width[g][three.trailing_zeros() as usize] *= 3;
                        three &= three - 1;
                    }
                }
            }
            for i in 0..len {
                if JOINT && ((ok >> i) & 1) == 0 {
                    continue;
                }
                let mask = i + 128 * half;
                let mut w = 1u16;
                for g in 0..G {
                    w *= width[g][i] - u16::from(mask & self.group[g] == 0);
                }
                total += w as usize;
                if G == 2 && !JOINT && ((any >> i) & 1) != 0 {
                    colour += w as usize;
                }
            }
        }
        stats.profiles += 1;
        stats.all = stats.all.max(total);
        stats.coloured = stats.coloured.max(colour);
    }

    fn walk<const G: usize, const JOINT: bool>(
        &self,
        r: usize,
        priorities: &Lists,
        current: &mut Orders,
        first: &[Restrictions; 2],
        stats: &mut Stats,
    ) {
        if r == self.receivers {
            self.evaluate::<G, JOINT>(first, current, stats);
            return;
        }
        for &p in &priorities[r] {
            current[r] = p;
            self.walk::<G, JOINT>(r + 1, priorities, current, first, stats);
        }
    }
}

fn restrictions(n: usize) -> [Restrictions; 2] {
    let mut first = [[0; EVENTS]; 2];
    for mask in 0usize..1 << n {
        for i in 0..n {
            if mask & (1 << i) != 0 {
                first[mask / 128][i] |= 1 << (mask % 128);
            }
        }
    }
    first
}

fn caps<const G: usize>(
    v: Profile,
    i: usize,
    key: Key,
    first: &[Restrictions; 2],
    out: &mut Table,
) {
    if i == v.n {
        // A common triple at size eight is handled by the companion
        // theorem. In pair tables retain these rows for other uses.
        if G == 3 && v.n == N && v.len.iter().all(|&x| x == 3) {
            return;
        }
        let (h, p) = Schedule::prepare(&v);
        h.walk::<G, false>(0, &p, &mut [[0; N]; N], first, out.entry(key).or_default());
        return;
    }
    let f = v.word[i][0];
    // Promoted first offers occupy the beginning of each group.
    let low = usize::from(i != 0 && f == v.word[i - 1][0] && v.len[i - 1] != 1);
    for t in low..=4 {
        let mut w = v;
        w.assign(i, t);
        let mut k = key;
        k[f * 5 + t] += 1;
        caps::<G>(w, i + 1, k, first, out);
    }
}

fn table<W: Write>(which: &str, out: &mut W) {
    let mut ran = false;
    for n in 2..=N {
        let first = restrictions(n);
        for a in 1..n {
            for b in 1..=a.min(n - a) {
                let c = n - a - b;
                if c > b {
                    continue;
                }
                let group = format!("{a}{b}{c}");
                let take = match which {
                    "small" => n < N,
                    "pairs" => n == N && c == 0,
                    "triples" => n == N && c != 0,
                    "all" => true,
                    _ => group == which,
                };
                if !take {
                    continue;
                }
                ran = true;
                let mut tab = Table::new();
                let v = Profile::new([a, b, c]);
                if c == 0 {
                    caps::<2>(v, 0, [0; 15], &first, &mut tab);
                } else {
                    caps::<3>(v, 0, [0; 15], &first, &mut tab);
                }
                let count: u64 = tab.values().map(|z| z.profiles).sum();
                eprintln!("{group} {} {count}", tab.len());
                for (key, t) in tab {
                    write!(out, "{group}").unwrap();
                    for j in [0, 5, 10] {
                        write!(out, "\t").unwrap();
                        for v in &key[j..j + 5] {
                            write!(out, "{v}").unwrap();
                        }
                    }
                    writeln!(out, "\t{}\t{}\t{}", t.profiles, t.all, t.coloured).unwrap();
                }
            }
        }
    }
    assert!(ran, "no matching partition");
}

// All distinct word arrangements in first priority order. The
// stronger label of two equal words is immaterial to the scan.
fn arrange(mut words: [u16; N], i: usize, first: &[Restrictions; 2], stats: &mut Stats) {
    if i == N {
        let v = Profile::from_words(&words);
        let (h, p) = Schedule::prepare(&v);
        h.walk::<2, true>(0, &p, &mut [[0; N]; N], first, stats);
        return;
    }
    let group = |w: u16| if w < 100 { w / 10 } else { w / 100 };
    for j in i..N {
        if group(words[j]) == group(words[i]) && !words[i..j].contains(&words[j]) {
            words.swap(i, j);
            arrange(words, i + 1, first, stats);
            words.swap(i, j);
        }
    }
}

fn joint<W: Write>(out: &mut W) {
    let first = restrictions(N);
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<u16> = line
            .split_whitespace()
            .map(|v| v.parse().unwrap())
            .collect();
        let mut stats = Stats::default();
        arrange(words.try_into().unwrap(), 0, &first, &mut stats);
        writeln!(out, "{line}\t{}\t{}", stats.profiles, stats.all).unwrap();
        eprintln!("{line} {} {}", stats.profiles, stats.all);
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let mut out = io::BufWriter::new(io::stdout().lock());
    match args.first().map(String::as_str) {
        Some("caps") if args.len() == 2 => table(&args[1], &mut out),
        Some("joint") if args.len() == 1 => joint(&mut out),
        _ => panic!("Use caps {{all|small|pairs|triples|partition}} or joint"),
    }
}
