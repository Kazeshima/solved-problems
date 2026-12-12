// Optional independent evaluation of all capped counts used in the
// seven-person certificate. Build verify_seven.rs with --cfg serial_check.
// A deterministic serial schedule is run for every proposer subset.
// Group restrictions are imposed by inclusion-exclusion.
use super::{Row, Ternary, Totals};

#[derive(Clone, Copy)]
struct History<const D: usize> {
    count: [u8; 7],
    held: [u8; D],
}

fn serial<const D: usize>(
    order: &[[usize; D]; 7],
    score: &[Row; D],
    caps: Row,
) -> [History<D>; 128] {
    let empty = History {
        count: [0; 7],
        held: [7; D],
    };
    let mut table = [empty; 128];
    for s in 1usize..128 {
        // Start from the completed run without the new sender, then
        // follow its rejection chain to closure. All previous events
        // remain legal when the new sender is added.
        let mut p = s.trailing_zeros() as usize;
        let mut state = table[s & (s - 1)];
        while (state.count[p] as usize) < caps[p] {
            let r = order[p][state.count[p] as usize];
            state.count[p] += 1;
            let old = state.held[r] as usize;
            if old == 7 {
                state.held[r] = p as u8;
                break;
            }
            if score[r][p] > score[r][old] {
                state.held[r] = p as u8;
                p = old;
            }
        }
        table[s] = state;
    }
    table
}

fn volume<const D: usize>(table: &[History<D>; 128], allowed: usize, weighted: bool) -> usize {
    let mut sum = 0;
    let mut k = allowed;
    loop {
        let mut free = allowed ^ k;
        let mut product = 1;
        while free != 0 {
            let p = free.trailing_zeros() as usize;
            product *= table[k | (1 << p)].count[p] as usize;
            free &= free - 1;
        }
        if weighted {
            let j = (k.count_ones() as usize).saturating_sub(3);
            // Bell recurrence through size four, derived from subsets.
            product *= [1, 2, 5, 15, 52][j];
        }
        sum += product;
        if k == 0 {
            break;
        }
        k = (k - 1) & allowed;
    }
    sum
}

pub(super) fn ternary(t: &Ternary, caps: Row, full: bool, result: &Totals) {
    let tab = serial(&t.order, &t.rank, caps);
    let mut mixed = 0isize;
    for excluded in 0usize..(1 << t.group_count) {
        let mut allowed = 0;
        for i in 0..7 {
            if excluded & (1 << t.order[i][0]) == 0 {
                allowed |= 1 << i;
            }
        }
        let count = volume(&tab, allowed, false) as isize;
        if excluded.count_ones() % 2 == 0 {
            mixed += count
        } else {
            mixed -= count
        }
    }
    assert_eq!(mixed, result.mixed as isize);
    if full {
        assert_eq!(volume(&tab, 127, true), result.common);
    }
    if t.group_count == 2 {
        let mut active = 0;
        for i in 0..7 {
            let q = tab[127].count[i] as usize;
            if t.order[i][..q].contains(&2) {
                active |= 1 << i
            }
        }
        assert_eq!(active, result.active);
    }
}

pub(super) fn four(pos: &[[usize; 4]; 7], pref: &[Row; 4], result: usize) {
    let mut order = [[0; 4]; 7];
    let mut score = [[0; 7]; 4];
    for r in 0..4 {
        for p in 0..7 {
            order[p][pos[p][r]] = r;
            score[r][pref[r][p]] = 7 - p;
        }
    }
    let tab = serial(&order, &score, [4; 7]);
    assert_eq!(volume(&tab, 127, false), result);
}
