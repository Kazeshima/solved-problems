//! An integer lower-bound certificate for the k = 3 transfer matrix in §7.
//!
//! The only estimates used here are inequalities in the final check. The
//! vector is generated deterministically and need not be an eigenvector.
//! We use at most 19 outgoing edges and strictly less than 2^58 per input
//! coordinate. All cross products in the certificate use u128.
use std::collections::HashMap;

#[derive(Clone, Copy, Hash, Eq, PartialEq, Debug)]
struct State {
    a: i16,
    b: i16,
    used: u32,
}

// Keep every surviving forward-reachable state, even those which cannot
// return to the root. The iterate at those states is identically zero.
// Distinct labels yielding parallel transitions are counted separately.
fn build(width: i16) -> (Vec<usize>, Vec<u32>) {
    assert!((1..=24).contains(&width));
    let root = State {
        a: -2,
        b: -1,
        used: 0,
    };
    let mut ids = HashMap::from([(root, 0_u32)]);
    let mut queue = vec![root];
    let mut start = vec![0];
    let mut adj = vec![];
    let mut cur = 0;
    while cur < queue.len() {
        let State { a, b, used } = queue[cur];
        for d in 0..=width.min(2 * b + 3 - a) {
            if used & (1 << d) != 0 {
                continue;
            }
            // Occupy u+d and advance past the new occupied initial segment.
            let mask = used | (1 << d);
            let jump = mask.trailing_ones() as i16;
            // Keep a subset of the transfer graph. Removing edges is safe
            // for a lower bound. This test discards excessively steep drops.
            let t = ((b - d) / 3).max(1);
            if d + t * (d - b) + 3 * t * (t + 1) / 2 < jump {
                continue;
            }
            let next = State {
                a: b - jump,
                b: d - jump,
                used: mask >> jump,
            };
            let id = ids.entry(next).or_insert_with(|| {
                queue.push(next);
                u32::try_from(queue.len() - 1).unwrap()
            });
            adj.push(*id);
        }
        start.push(adj.len());
        cur += 1;
    }
    (start, adj)
}

fn main() {
    let width: i16 = 18;
    let rounds: usize = 256;
    let (start, adj) = build(width);
    let n = start.len() - 1;
    println!("k=3 W={width} states={n} edges={}", adj.len());
    assert_eq!((n, adj.len()), (9_393_531, 27_364_834));
    let mut x = vec![0_u64; n];
    x[0] = 1;
    let mut y = vec![0_u64; n];
    let den = 1_000_000_000_u128;
    let target = 2_514_114_192_u128;
    for t in 0..=rounds {
        let mut mx = 0;
        for i in 0..n {
            y[i] = adj[start[i]..start[i + 1]]
                .iter()
                .map(|&j| x[j as usize])
                .sum();
            mx = mx.max(y[i]);
        }
        if t % 64 == 0 || t == rounds {
            let lo = x
                .iter()
                .zip(&y)
                .filter(|(a, _)| **a > 0)
                .map(|(&a, &b)| (b as u128 * den) / a as u128)
                .min()
                .unwrap();
            let live = x.iter().filter(|v| **v > 0).count();
            let q0 = ((y[0] as u128) * den) / (x[0] as u128);
            println!("step={t} lower={lo}/{den} root={q0}/{den} positive={live}");
        }
        if t == rounds {
            // Verify every coordinate, including those outside the support.
            assert!(x[0] > 0);
            assert_eq!(x.iter().filter(|v| **v > 0).count(), 1_404_859);
            for (&a, &b) in x.iter().zip(&y) {
                assert!(den * u128::from(b) >= target * u128::from(a));
            }
            println!("Verified {den} Ax >= {target} x in all {n} coordinates.");
            break;
        }
        // Floor after dividing by the smallest power of two that gives
        // every coordinate fewer than 59 bits.
        let shift = 6_u32.saturating_sub(mx.leading_zeros());
        for v in &mut y {
            *v >>= shift;
        }
        std::mem::swap(&mut x, &mut y);
    }
}
