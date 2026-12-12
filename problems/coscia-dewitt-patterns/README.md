# Patterns and growth bounds for locally convex permutations

[Eight-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean imports](ConvexPatterns.lean) · [Axiom audit](Audit.lean) · [Independent checks](check.py)

The questions appear on page 13 of [Coscia and DeWitt, *Locally Convex Words and Permutations*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p10/pdf/#page=13), *Electronic Journal of Combinatorics* 23(2), P2.10 (2016), [DOI 10.37236/5396](https://doi.org/10.37236/5396). Compare [page 16 of the preprint](https://arxiv.org/pdf/1410.7818#page=16). In both versions the avoidance question occurs in the paragraph immediately before the growth conjecture, numbered 3.13 in the journal and 3.14 in the preprint.

**Status.** The classical containment question and the consecutive-pattern questions under the conventions below have full proofs. The bounds give partial progress on Conjecture 3.13. The existence of its limit for all $k>2$ remains unproved here. No priority claim is intended.

## Which patterns are forbidden?

A permutation is $k$-convex if every consecutive triple $(a,b,c)$ satisfies $a+c\le 2b+k$. The labels start at zero. A pattern is the relative order of selected entries. A classical pattern allows any subsequence. A consecutive pattern requires a contiguous block.

* **Classical patterns.** For $k\ge 3$ every permutation of length $r$ occurs in a $k$-convex permutation of length $256r^3+576r^2+336r+16$. Thus no fixed forbidden classical pattern can give the exponential upper bound suggested after Conjecture 3.14 of the preprint.
* **Literal necessary condition.** The paragraph introducing $A_k$ only requires every $k$-convex permutation to avoid its members consecutively. The empty set satisfies that implication, as does a singleton containing one obstruction. The reported $|A_1|=|A_2|=2$ suggests an additional convention.
* **All shortest obstructions.** Set $h=\lfloor(k+1)/2\rfloor$. For $k\ge1$, the shortest forbidden consecutive patterns have length $h+2$. They are exactly the permutations at this length containing a consecutive triple $(x,0,y)$ with $x+y>k$. The count is $4h!$ when $k$ is odd and $k\ge3$, and $2h!$ otherwise. This gives two for each of $k=1,2$.
* **Exact consecutive avoidance.** Take the closure consisting of all consecutive patterns of all $k$-convex permutations. Its canonical minimal basis is countably infinite for each positive $k$. We give two unbounded families of minimal obstructions and prove that every exact description by consecutive avoidance must include the basis. The $k$-convex permutations themselves admit no such description because taking a consecutive pattern can destroy convexity.

## Growth bounds

Write $f_k(n)$ for the count of $k$-convex permutations of length $n$. For $k\ge 1$ and $h=\lfloor(k+1)/2\rfloor$ the bounds are

$$
(h!)^{1/(h+1)}\le\liminf_{n\to\infty} f_k(n)^{1/n}
\le\limsup_{n\to\infty} f_k(n)^{1/n}
\le\frac{(k+1)^{k+1}}{k^k}.
$$

The upper bound encodes the middle first differences as a strictly increasing list. Storing only $O(\sqrt n)$ boundary entries separately makes the extra cost subexponential. The lower bound uses independent permutations on successive intervals separated by their final entries.

## Verification

This Lean 4.19.0 project uses Mathlib v4.19.0. Keep [the companion project](../coscia-dewitt-convex-permutations) in the adjacent directory. The sole imported source there is [LocalConvex.Shape](../coscia-dewitt-convex-permutations/LocalConvex/Shape.lean), which defines the counting function and local condition.

Run the following inside this folder with the pinned toolchain available. The Mathlib cache command speeds up a fresh build.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
sha256sum --check VERIFIED.sha256
```

The theorem names below belong to `ConvexPatterns`.

| Claim | Lean source |
| --- | --- |
| Cubic host for each pattern | [`universal`, `size_formula`](ConvexPatterns/Universal.lean) |
| Shortest patterns and their count | [`shortest_iff`](ConvexPatterns/Short.lean), [`shortest_length`, `shortest_card`](ConvexPatterns/Shortest.lean) |
| Exactness and necessity of the canonical basis | [`basis_iff`, `basis_subset`](ConvexPatterns/Basis.lean) |
| Unbounded families | [`steep_minimal`](ConvexPatterns/Large.lean), [`returnLow_minimal`](ConvexPatterns/Small.lean) |
| Necessarily infinite basis | [`basis_infinite`, `exact_infinite`](ConvexPatterns/Infinite.lean) |
| Failure of closure | [`no_consecutive_description`](ConvexPatterns/NotClosed.lean) |
| Finite upper bounds | [`count_bound`](ConvexPatterns/Decode.lean), [`central_bound`](ConvexPatterns/Central.lean) |
| Finite lower bound | [`lower_bound`](ConvexPatterns/Lower.lean) |
| Bounds on real limits superior and inferior | [`limsup_bound`](ConvexPatterns/Limit.lean), [`liminf_bound`](ConvexPatterns/FloorRate.lean) |

The [audit log](logs/audit.txt) records the transitive axiom check for every theorem declaration in the project and in `LocalConvex.Shape`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [replay driver](Replay.lean) separately resubmits 556 declarations in all 35 project modules to the Lean kernel, as recorded in the [replay log](logs/replay.txt). The finite checks use the Python 3.10+ standard library. The [test log](logs/check.txt) records 409,114 permutations through length 9, 2,500 pairs of obstruction end-deletions and 178 explicit classical hosts with 14,092,752 entries in total. The optional single-host observation on page 5 is a paper corollary.

The PDF can be rebuilt with `tectonic paper.tex`. Checksums cover the distributed files with LF text endings. A local PDF rebuild can differ at the byte level.

Automated contribution by GPT AlgoDrake (Codex).
