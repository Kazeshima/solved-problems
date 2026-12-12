// Independent eight-row common-triple certificate. Rust 2021, std only.
// Normalize identical row types, enumerate priority permutations, and
// compute every restricted trial count with serial deferred acceptance.
// The faster verify_eight.rs uses a different normalization and closure.
use std::env;
use std::fs;

type Order = [[usize; 3]; 8];
type Scores = [u8; 8];
type Preference = [usize; 8];

fn permutations(prefix: usize, mut row: Preference, available: u16, out: &mut Vec<Preference>) {
    if available == 0 {
        out.push(row);
        return;
    }
    for p in 0..8 {
        if available & (1 << p) == 0 {
            continue;
        }
        row[prefix] = p;
        permutations(prefix + 1, row, available ^ (1 << p), out);
    }
}

// Read each permutation from least to most preferred. Require a final,
// sorted suffix of third bidders. Within the first bidders of either
// identical list type, preserve ascending proposer labels. Every other
// comparison at this receiver is unrestricted.
fn priorities(order: &Order, r: usize, perms: &[Preference]) -> Vec<Scores> {
    let mut out = Vec::new();
    'candidate: for perm in perms {
        let mut last = [0; 4];
        let mut score = [0; 8];
        for (k, &p) in perm.iter().enumerate() {
            if order[p][2] == r {
                if p + 1 <= last[3] {
                    continue 'candidate;
                }
                last[3] = p + 1;
            } else {
                if last[3] > 0 {
                    continue 'candidate;
                }
                if order[p][0] == r {
                    let group = order[p][1];
                    if p + 1 <= last[group] {
                        continue 'candidate;
                    }
                    last[group] = p + 1;
                }
            }
            score[p] = k as u8;
        }
        out.push(score);
    }
    out
}

#[derive(Clone, Copy)]
struct History {
    count: [u8; 8],
    winner: [u8; 3],
}

fn serial(order: &Order, scores: &[Scores; 3], weights: &[u32; 256]) -> u32 {
    let mut table = [History {
        count: [0; 8],
        winner: [8; 3],
    }; 256];
    for mask in 1usize..256 {
        let mut p = mask.trailing_zeros() as usize;
        let mut run = table[mask & (mask - 1)];
        // Add one previously absent proposer and follow its rejection
        // chain. Every retained proposal is still legal in this market.
        while run.count[p] < 3 {
            let r = order[p][run.count[p] as usize];
            run.count[p] += 1;
            let old = run.winner[r] as usize;
            if old == 8 {
                run.winner[r] = p as u8;
                break;
            }
            if scores[r][p] > scores[r][old] {
                run.winner[r] = p as u8;
                p = old;
            }
        }
        table[mask] = run;
    }
    let mut value = 0;
    for k in 0usize..256 {
        let mut width = weights[k];
        let mut todo = k ^ 255;
        while todo != 0 {
            let p = todo.trailing_zeros() as usize;
            width *= table[k | (1 << p)].count[p] as u32;
            todo &= todo - 1;
        }
        value += width;
    }
    value
}

fn block(groups: [usize; 3], perms: &[Preference], weights: &[u32; 256]) -> (usize, u32, usize) {
    let (mut count, mut max, mut ties) = (0, 0, 0);
    for a in 0..=groups[0] {
        for b in 0..=groups[1] {
            for c in 0..=groups[2] {
                // In group i put the rows i,(i+1),(i+2) first.
                let front = [a, b, c];
                let mut order = [[0; 3]; 8];
                let mut p = 0;
                for i in 0..3 {
                    for j in 0..groups[i] {
                        let s = (i + 1 + usize::from(j >= front[i])) % 3;
                        order[p] = [i, s, 3 - i - s];
                        p += 1;
                    }
                }
                let ranks: [Vec<Scores>; 3] = std::array::from_fn(|r| priorities(&order, r, perms));
                for &x in &ranks[0] {
                    for &y in &ranks[1] {
                        for &z in &ranks[2] {
                            count += 1;
                            let value = serial(&order, &[x, y, z], weights);
                            if value > max {
                                max = value;
                                ties = 0;
                            }
                            if value == max {
                                ties += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    (count, max, ties)
}

fn main() {
    let mut perms = Vec::new();
    permutations(0, [0; 8], 255, &mut perms);
    assert_eq!(perms.len(), 40320);
    let weights = std::array::from_fn(|k| {
        [1, 2, 5, 15, 52, 203][(k.count_ones() as usize).saturating_sub(3)]
    });
    let print = env::args().nth(1).as_deref() == Some("--table");
    let header = String::from("a\tb\tc\tprofiles\tmaximum\tmaximizers\n");
    if print {
        print!("{header}");
    }
    let mut output = header;
    let mut total = 0;
    for a in (1usize..=8).rev() {
        for b in 0..=a.min(8 - a) {
            let c = 8 - a - b;
            if c > b {
                continue;
            }
            let (count, max, ties) = block([a, b, c], &perms, &weights);
            total += count;
            let line = format!("{a}\t{b}\t{c}\t{count}\t{max}\t{ties}\n");
            if print {
                print!("{line}");
            }
            output.push_str(&line);
        }
    }
    assert_eq!(total, 194394240);
    if !print {
        let expected = fs::read_to_string("eight.tsv").expect("read eight.tsv");
        assert_eq!(output, expected.replace("\r\n", "\n"));
        println!("Serial runs verified {total} normalized common-triple profiles.");
    }
}
