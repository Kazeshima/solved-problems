# Minimum insertion degree for a common primitive period

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](Singleton) · [Independent check](verify.py)

This project proves Charles E. Hughes's **periodic-family degree criterion** in [Ma, Zhang and Hughes, version 2, page 13](https://arxiv.org/pdf/2610.39941#page=13). It also answers the **second degree-three question** in [Section 10, page 18](https://arxiv.org/pdf/2610.39941#page=18) about an exact exchange after changing the source labels. The results apply to arbitrary finite words over any alphabet, assuming the common-period factorization below.

## Statement

A mask of a shuffle of ordered words $u,v$ labels each output position by its source, preserving the order in both words. Write $d(w)$ for the minimum number of runs of the inserted source $u$ among all masks of $w$.

Consider $u=abc$, $v=LPQR$ and $w=LaPbQcR$, with nonempty $a,b,c,P,Q$ and arbitrary contexts $L,R$. Suppose $T$ is primitive, $h,j,k,\ell$ are positive integers and

$$
ab=T^h,\qquad bc=T^j,\qquad P=T^k,\qquad Q=T^\ell.
$$

The exact degree is given by the following table.

| Condition | $d(w)$ |
| --- | --- |
| $\lvert b\rvert\ge \lvert T\rvert$ | 1 |
| $\lvert b\rvert<\lvert T\rvert$ and $k>h$, $k\ge j$, $\ell>j$, $\ell\ge h$ | 3 |
| Every other case | 2 |

Taking $T=ABA$ for distinct letters $A,B$, $b=A$ and empty contexts gives Hughes's stated conjecture. The proof uses the positions where letters one period apart disagree. It covers cuts inside either context, even when the inserted word overlaps a boundary.

At each separator, move the separator past the preceding or following inserted run, then minimize over every mask of the resulting word. When $\lvert b\rvert<\lvert T\rvert$, write $P=P_0b$. Equation (6) of Ma, Zhang and Hughes replaces the two separators $P,Q$ by $P_0,bQ$ without changing either source or the output. The exchange degrees are

| Mask | 1L | 1R | 2L | 2R |
| --- | --- | --- | --- | --- |
| Original | 1 | 1 | 1 | 1 |
| Shifted, $h=k$ | 2 | 1 | 1 | 1 |
| Shifted, $h\ne k$ | 2 | 1 | 1 | 2 |

In particular a degree-three input in this family has a second minimum mask whose 1L and 2R exchanges both have degree two. The shifted 1L word is $LP_0T^hbQcR$. Its degree is two even when $w$ already has degree two.

## Provenance and scope

- [Charles E. Hughes, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9) asks whether every fixed pair of words has an initial interval of attainable positive minimum degrees.
- [Haobo Ma, Wenlin Zhang and Charles E. Hughes](https://arxiv.org/abs/2610.39941v2) introduced the relabeling, proved the shifted 1L result for a special infinite family in Theorem 9, and verified the degree-three repair through combined length 30 in Proposition 11. [Version 1](https://arxiv.org/pdf/2610.39941v1#page=13) describes the four inequalities as a computational observation. Version 2 credits Hughes and states the conjecture explicitly.
- The common-period hypothesis is an assumption. Whether every minimum three-run mask whose four exchanges all have degree one admits that factorization is a separate question. These results do not settle unrestricted Singleton No-Gap or the general block-exchange problem.
- Searches for the named criterion, the source title, Singleton No-Gap and common-period repair found the preprint and its mirrors. This search offers no guarantee of priority. The argument, code and write-up were produced with automated assistance and have not undergone independent peer review.

## Reproduce

From this directory, with Lean 4.19.0 and Python 3 installed, run

```sh
lake build
lake env lean Audit.lean
python verify.py
```

The Lean project uses the standard library only. [Audit.lean](Audit.lean) checks every theorem declaration in the project modules, including generated and private declarations. It traverses dependencies with Lean's axiom collector, allowing only `propext`, `Quot.sound` and `Classical.choice`. The [recorded audit](logs/audit.txt) covers 572 theorem declarations, with 14 principal results checked individually.

The [source-grid check](logs/checks.txt) recomputes the original degree and exchange vectors directly. It includes all $7^4$ tuples from the paper's ABA experiment, 7,452 binary primitive-root cases and 1,200 seeded contextual cases with both short and long overlaps. It reproduces 371 degree-three tuples in the ABA experiment. The Lean proofs use no finite-search results.

Rebuild the PDF with `tectonic paper.tex`. [VERIFIED.sha256](VERIFIED.sha256) records the source, PDF and check-log digests. With LF line endings, verify the published files before rebuilding with `sha256sum -c VERIFIED.sha256`.

## Formalization map

All public declarations below are in the namespace `Hughes`.

| Component | Role |
| --- | --- |
| [Blocks](Singleton/Blocks.lean), [Rotation](Singleton/Rotation.lean) | Insertion slots, minimum positive degree, clipping and endpoint rotations |
| [Period](Singleton/Period.lean), [Family](Singleton/Family.lean) | Primitive words, repeated letters and the common-period hypothesis |
| [Pattern](Singleton/Pattern.lean), [Bands](Singleton/Bands.lean) | Period breaks and their positions |
| [Bounds](Singleton/Bounds.lean), [Exclude](Singleton/Exclude.lean), [Witnesses](Singleton/Witnesses.lean) | Two-slot obstruction, explicit factorizations and `Family.criterion_iff` |
| [Cyclic](Singleton/Cyclic.lean), [Swap](Singleton/Swap.lean), [Repair](Singleton/Repair.lean) | One-slot obstruction for both the original and the shifted 1L words |
| [RightBands](Singleton/RightBands.lean), [RightProof](Singleton/RightProof.lean) | One-slot obstruction for the shifted 2R word |
| [Vectors](Singleton/Vectors.lean) | `Family.original_vector`, `Family.shifted_vector`, `Family.repair` |
| [Degree](Singleton/Degree.lean) | Full `Family.degree` formula and `ABA_criterion` |
