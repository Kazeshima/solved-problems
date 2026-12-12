// Refine the value table on the 44 split. The two optional
// enumerators call the companion's actual prefix evaluators.
type Bins = [usize; 165];

#[allow(dead_code)]
mod closure {
    include!("../ishida-state-maximum/verify_eight.rs");

    pub fn histogram() -> super::Bins {
        let first = [membership(false), membership(true)];
        let weights =
            std::array::from_fn(|k| [1, 1, 1, 1, 2, 5, 15, 52, 203][k.count_ones() as usize]);
        let mut bins = [0; 165];
        let mut count = 0;
        for mask in 0usize..256 {
            let order: Lists = std::array::from_fn(|i| {
                let f = i / 4;
                let s = (f + 1 + ((mask >> i) & 1)) % 3;
                [f, s, 3 - f - s]
            });
            let rows: [Vec<Row>; 3] = std::array::from_fn(|r| rankings(&order, 8, r));
            for &u in &rows[0] {
                for &v in &rows[1] {
                    for &w in &rows[2] {
                        count += 1;
                        let value = weighted(&order, &[u, v, w], &first, &weights);
                        if value >= 35600 {
                            bins[value - 35600] += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(count, 14002560);
        bins
    }
}

#[allow(dead_code)]
mod chains {
    include!("../ishida-state-maximum/serial_eight.rs");

    pub fn histogram() -> super::Bins {
        let mut perms = Vec::new();
        permutations(0, [0; 8], 255, &mut perms);
        assert_eq!(perms.len(), 40320);
        let weights = std::array::from_fn(|k| {
            [1, 2, 5, 15, 52, 203][(k.count_ones() as usize).saturating_sub(3)]
        });
        let mut bins = [0; 165];
        let mut count = 0;
        for a in 0..=4 {
            for b in 0..=4 {
                let order: Order = std::array::from_fn(|i| {
                    let f = i / 4;
                    let j = i % 4;
                    let s = (f + 1 + usize::from(j >= [a, b][f])) % 3;
                    [f, s, 3 - f - s]
                });
                let rows: [Vec<Scores>; 3] = std::array::from_fn(|r| priorities(&order, r, &perms));
                for &u in &rows[0] {
                    for &v in &rows[1] {
                        for &w in &rows[2] {
                            count += 1;
                            let value = serial(&order, &[u, v, w], &weights);
                            if value >= 35600 {
                                bins[value as usize - 35600] += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(count, 14002560);
        bins
    }
}

fn main() {
    let fast = closure::histogram();
    match std::env::args().nth(1).as_deref() {
        Some("--serial") => assert_eq!(fast, chains::histogram()),
        None => (),
        _ => panic!("Use peaks [--serial]"),
    }
    assert_eq!(fast[164], 96);
    assert_eq!(fast[146], 96);
    assert!(fast[147..164].iter().all(|&x| x == 0));
    for (i, &n) in fast.iter().enumerate() {
        if n > 0 {
            println!("{}\t{}", i + 35600, n);
        }
    }
}
