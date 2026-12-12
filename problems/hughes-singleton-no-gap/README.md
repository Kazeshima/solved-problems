# The first possible gap in singleton insertion spectra

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](NoGap.lean) · [Axiom audit](Audit.lean) · [Independent check](verify.py)

This is a **partial answer to Hughes's Singleton No-Gap conjecture** for a pair of finite words over an arbitrary alphabet. We rule out a missing degree two without any restriction on the words. We prove the entire interval property for several infinite classes. The general conjecture and the stronger question about exchanges from minimum masks remain open.

## Question and conventions

Write $u$ for the inserted word and $v$ for the base. A mask assigns each output position to one of the two sources, preserving both words in order. The degree of a shuffle is the least positive number of insertion slots sufficient to make it. Equivalently, minimize the number of inserted-source runs over all its masks, with a floor of one. In particular the empty inserted word gives degree one. Let $D(u,v)$ be the set of degrees across all outputs.

- Charles E. Hughes asks whether $D(u,v)$ is always an initial interval in [arXiv:2608.27755v2, Section 11, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9). Theorem 9 there handles a unary inserted word.
- Haobo Ma, Wenlin Zhang and Charles E. Hughes give unary cases for either role and exact block exchanges in [arXiv:2610.39941v2, Theorem 4](https://arxiv.org/pdf/2610.39941#page=6). [Section 10](https://arxiv.org/pdf/2610.39941#page=18) asks whether every output of degree $r>1$ has *some* minimum mask and a block exchange with resulting degree $r-1$. This would imply the interval property.

The present proofs concern a single fixed pair. The [companion project](../hughes-singleton-insertion/) treats a periodic family and a different exchange question.

## Results

**The first possible gap.** If any degree greater than one occurs, two occurs. In fact, equality of the one-slot and two-slot languages implies equality with the full shuffle. Here is the full list of pairs attaining only degree one. The last three rows use distinct letters $x,y$.

| Inserted word | Base | Condition |
|---|---|---|
| Length at most one | Arbitrary | |
| Arbitrary | Empty | |
| At most one occurrence of a letter other than $x$ | $x^n$ | $n>0$ |
| $xy$ | $x^c y^d$ | $c,d>0$ |
| $x^p y$ | $x^c y$ | $2\le p\le c+1$ |
| $x y^q$ | $x y^d$ | $2\le q\le d+1$ |

**No gaps at any degree.** The full conclusion follows if any of the following holds.

1. The sources have no common contiguous factor $xy$ with $x\ne y$. This includes any pair whose alphabets share at most one letter. The condition is equivalent to all masks of each output reaching the same positions of both sources at every change of letter. As a result, each adjacent exchange of opposite tags and letters changes the minimum degree by at most one.
2. Each source consists of at most two constant runs. When they share a transition, write $u=x^p y^q$ and $v=x^c y^d$. If $H=\max(\min(q,c),\min(p,d))$, the maximum degree lies between $\max(1,H)$ and $H+1$. An alternating factor witnesses every positive degree through $H$.
3. One source is $x^p y$ or $y x^p$, in either role. The other word is arbitrary. The proof counts enlarged gaps between letters different from $x$, and chooses a suffix that restricts where the exceptional letter can come from.

**Adjacent exchanges can skip arbitrarily many degrees.** Let $u=x^ny$ and $v=(x^{n-1}y)(x^{n-2}y)\cdots(x^0y)x$ for $n\ge1$, with $x\ne y$. Place one inserted $x$ before each parenthesized factor. The remaining inserted $y$ and base $x$ can finish in either order. The minimum degree jumps from one to $n+1$. For example, with $u=001$ and $v=0110$, the outputs `0010110` and `0010101` have degrees one and three. The first displayed mask in this construction is nonminimum. This leaves the minimum-mask question intact.

## Formal results

The project uses Lean 4.19.0, its standard library and a sibling Lake path dependency. Only [`Singleton.Blocks`](../hughes-singleton-insertion/Singleton/Blocks.lean) is imported from that package. It supplies the common slot relation `Hughes.Insert`, the positive minimum `Hughes.Exact` and elementary one-slot and two-slot lemmas. All results below are in `Hughes.Gap`.

| Topic | Main declarations |
|---|---|
| Classification and stabilization | [`stalled_iff`, `all_one_iff`, `stabilization`, `two_iff`, `no_gap_two`, `through_three`](NoGap/Classification.lean) |
| Rigidity of the source positions | [`rigid_cuts_iff`](NoGap/Converse.lean), [`Same.split`](NoGap/Rigid.lean) |
| Adjacent exchanges and disjoint transitions | [`adjacent_bound`, `apart_interval`, `one_common_interval`](NoGap/Interval.lean) |
| Aligned sources | [`source_bound`](NoGap/Capacity.lean), [`aligned_witness`, `aligned_interval`](NoGap/Aligned.lean) |
| At most two constant runs each | [`two_runs_interval`](NoGap/TwoRuns.lean) |
| Exceptional letter in the inserted word | [`terminal_interval`, `initial_interval`](NoGap/Marker.lean) |
| Exceptional letter in the base | [`base_terminal_interval`, `base_initial_interval`](NoGap/Dual.lean) |
| Unbounded adjacent jumps | [`jump_family`, `adjacent_jump`](NoGap/Jump.lean) |

To reproduce the checks, run these commands from this directory in a checkout containing the sibling package.

```sh
lake build
lake env lean Audit.lean
python3 verify.py
```

[Audit output](logs/audit.txt) records 427 checked theorem declarations, including private and generated declarations and the imported module. All transitive axioms are among `propext`, `Classical.choice` and `Quot.sound`. The audit separately checks 32 named claims and fails on a missing target or a disallowed dependency.

[Enumeration output](logs/enumeration.txt) covers all 20,481 binary ordered pairs of total length at most ten and all 83,653 ternary ordered pairs of total length at most eight, including empty words. It also checks aligned exponents from zero through four, and independently computes the adjacent-jump examples through $n=30$ by dynamic programming. These checks are independent of the proofs.

Build the paper with `tectonic paper.tex`. The [file digests](VERIFIED.sha256) use LF for text. The PDF digest covers the supplied binary. This contribution, including the paper, Lean formalization and check program, was prepared by an automated assistant.
