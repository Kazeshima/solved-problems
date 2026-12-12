# Transversal gate orders on seven, eight and nine qubits

[English paper](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean results](Transversal.lean) · [57 high-order families](data/FAMILIES.md) · [Full data](data/extremes.json)

What projective orders can a single tensor product of one-qubit unitaries induce on a quantum code that corrects one error? Let $\mathcal S_n$ range over all exact complex $n$-qubit codes of dimension $K\ge2$ and distance $d\ge3$. The logical order is the least positive power acting as a scalar on the code. Individual factors may differ. The gate does not permute the sites.

| $n$ | Projective logical orders $\mathcal S_n$ | Maximum | Moduli of codes attaining the maximum |
| --- | --- | --- | --- |
| 7 | $1,\ldots,18$ | 18 | One circle |
| 8 | $1,\ldots,40$ and $42$ | 42 | One seven-dimensional torus |
| 9 | $1,\ldots,98$ and $100,101,102,104,105,108,110$ | 110 | Three disjoint nine-dimensional tori |

All 164 pairs occur with $K=2$ and $d=3$. The upper bounds include degenerate and nonadditive codes. For the classification, two **code spaces** are equivalent under a tensor product of local unitaries and a permutation of the qubits. The choice of logical basis and the particular gate are forgotten.

**Theorem 2 of the paper** classifies every code admitting an order at least 17, 37 or 99 for $n=7,8,9$ respectively. There are 57 torus components across these lengths. Each such code has $K=2$, $d=3$ and full projective product-unitary group dihedral of size $2m$. Table 2 on page 7 gives the dimensions and multiplicities for each order $m$. The classification of code spaces is restricted to these high orders.

## Public problem and previous results

- [Chao Zhang, Zipeng Wu, Shilin Huang and Bei Zeng, *Transversal Gates in Nonadditive Quantum Codes*](https://arxiv.org/abs/2504.20847) suggested maximality of $\mathrm{BD}_{36}$ at seven qubits and reported missing eight-qubit cases including $\mathrm{BD}_{82}$ and $\mathrm C_{82}$ on [page 15](https://arxiv.org/pdf/2504.20847#page=15). Their $\mathrm{BD}_{2m}$ has projective rotation order $m$. [Table 3](https://arxiv.org/pdf/2504.20847#page=9) gives isolated seven-qubit signature values. We obtain exactly those values at orders 17 and 18, with a circle of inequivalent codes for each.
- [Xi He, Chao Zhang, Shilin Huang and Bei Zeng, *Finite Classification of Transversal Diagonal Gates Beyond Stabilizer Codes*](https://arxiv.org/abs/2610.29955), [Eq. (81), Lemma III.10 and Corollary III.11](https://arxiv.org/pdf/2610.29955#page=23), give the rank-two affine-span argument and the bounds 18, 42 and 120. Together with the preceding constructions these already imply the seven- and eight-qubit maxima for $K=2$. [Miodrag Živković’s binary matrix tables](https://arxiv.org/abs/math/0511636) also exclude the missing order 41 through Smith factors.
- The nine-qubit spectrum and the classification of the high-order codes extend the published searches. The finite computation here is independent of the published matrix tables. A literature search found no prior full classification in this scope. Priority is not asserted.

The proof uses the [Knill–Laflamme error-detection criterion](https://arxiv.org/abs/quant-ph/9604034). It is an automated research contribution and awaits independent peer review.

## Why the arithmetic bound 120 is too large

First and second moments of the bits agree on all logical states in a fixed product basis. The expectation of the square of any affine function is therefore common to the states. Their supports have the same real affine hull. A basis of one support, completed when needed by Hamming neighbours, gives an integer affine evaluation matrix. Common denominators of its inverse annihilate the projective action.

Above the stated cutoffs we enumerate sign matrices of orders 8, 9 and 10. Only five canonical lists of exponents can yield order 120. Each list has precisely two subset-sum fibres big enough to support a logical eigenstate. Their eigenvalue ratios have respective orders 15, 24, 30, 20 and 40. The same power works for every eigenvalue in the code, including at higher $K$. The proof never assumes that some ratio of two eigenvalues witnesses the order of the whole gate.

At the remaining high orders each admissible support pair consists of complementary simplices. Quadratic moments fix the probabilities, and the two-site matrix units reduce the remaining equations to equalities or sign changes on a graph. Rank-one two-site correlation matrices force local equivalences to respect the computational axes. The 57 squared signatures are pairwise distinct and constant on each torus. Thus this invariant identifies the connected component but loses the continuous parameters within it.

## Reproduce the checks

Use Python 3.10 or later, [Rust 1.84](https://doc.rust-lang.org/std/primitive.i128.html#method.isqrt) or later, and the pinned Lean and mathlib 4.19.0. The mathematical checks in Python use only the standard library. The Rust programs use no external crates. Run these commands from this directory.

```sh
python verification/catalogue.py
python verification/extremes.py
lake exe cache get
lake build
lake env lean tests/Audit.lean
```

The [axiom audit](tests/audit.log) and [optional kernel replay](tests/replay.log) have saved transcripts. To check the files in an LF checkout, run `sha256sum -c VERIFIED.sha256`.

The second command compiles [upper.rs](verification/upper.rs) with overflow checks enabled, reruns the exhaustive search and compares [the recorded census](data/census.txt). For every leaf and every choice of distinguished column it checks the integer inverse identity $MY=QI$ directly. It then uses exact rational elimination to recheck all 266 canonical angle lists and every record of [extremes.json](data/extremes.json). The 2,107, 8,765 and 6,232 leaves are search counts that can include equivalent matrices. For a faster data-only check use `--cached` to skip both Rust searches.

The same command runs [a second enumeration](verification/projection.md) using [projection.rs](verification/projection.rs). It fixes the affine column, chooses rows by orthogonal projection and computes the inverse by fraction-free Gauss–Jordan elimination. Its 65,754 leaves yield the same 44 determinant-denominator pairs and 266 canonical characters as the first search.

[The independent Pauli checker](verification/catalogue.py) works in the rational span of squarefree radicals and their imaginary multiples. It tests every Pauli of weight at most two and exhibits failure of detection at weight three. Both scripts compare Lean literals with the verified input records. The options `catalogue.py --write-lean` and `extremes.py --write` regenerate the corresponding files.

[A separate cross-check](verification/crosscheck.py), included in the second command, uses spin coordinates and integer row elimination. It confirms that each of the 266 angle lists has exactly two full-dimensional fibres of size $n+1$. It reconstructs the phase constraints directly from the two-site matrix units. For the local symmetry check it computes the singular values of the two-qubit correlation matrices under left and right rotations, then enumerates all compatible weighted word symmetries. After factoring out the global swap, these weighted word symmetry groups have size 1 on 51 types, size 2 on four types and size 4 on two types. All fix the phase ratios. Since the words in one support are affinely independent, their images determine the entire word map. For each type the search attains the upper bound $\prod_w c_w!$ from the multiplicities $c_w$ of the weights.

## Formal scope

| Claim | Verification |
| --- | --- |
| Every listed order is attained by an exact two-dimensional detecting code | [`Transversal.achievable`](Transversal.lean) is unconditional. [The construction](Transversal/Construction.lean) proves the complex amplitudes, normalization, error detection and primitive logical phase. The kernel checks all certificate conditions and divisor coverage. |
| Every high-order representative admits arbitrary componentwise twists | [`High.all_twists`](Transversal/High.lean) and [the family proof](Transversal/Families.lean) verify the 57 representatives and all unit phases constant along graph edges. |
| Affine moment transfer, padding and the denominator reduction | [Moments](Transversal/Moments.lean), [Frame](Transversal/Frame.lean) and [Denominator](Transversal/Denominator.lean) give unconditional theorems on supports and a common denominator for all companions. [`DiagonalBasis.finite_order`](Transversal/Census.lean) proves unconditional finiteness for an arbitrary number of logical eigenvectors. |
| Rejection of the five order-120 classes | [Fibres](Transversal/Fibres.lean) proves the counts by kernel reduction. [`Exceptional.no_eigenbasis`](Transversal/Census.lean) treats every eigenvalue at once, with arbitrary relabellings and unknown powers of the generator. |
| Upper bound for all code dimensions in local diagonal coordinates | [`eigenbasis_iff_of_census`](Transversal.lean) takes the explicit arithmetic predicate [`MatrixCensus`](Transversal/Census.lean) as a hypothesis. The signed-matrix enumeration and Sections 2–4 of the paper establish this predicate **outside Lean**. |
| Local diagonalization, complete classification, equivalence and exact distance | The written proof and [exact finite calculations](verification/extremes.py) establish these claims. The Lean model imposes detection through weight two, so the distance-three equality uses the separate weight-three check. |

The model [`DiagonalBasis`](Transversal/Census.lean) starts after local diagonalization. It contains one reference vector and any positive number of companions, with pairwise Knill–Laflamme tests. `JointOrder` specifies the least positive power fixing all the eigenvalues after normalizing the reference to one. The arithmetic assumption is exactly the same for the arbitrary-size basis and the two-vector corollary [`realized_iff_of_census`](Transversal.lean).

The axiom test admits only `propext`, `Classical.choice` and `Quot.sound` across all theorem declarations of the project, including private lemmas. The audit traverses 1,595 theorem entries in 14 modules. No extra axiom stands for the arithmetic census. An optional second kernel pass over the serialized project declarations is available with `lake env lean --run tests/Replay.lean`. It checks duplicate equation proofs under fresh names and reports the compiler-generated executable helpers excluded from the logic.

## Reading the data

Each row of [seven.json](data/seven.json), [eight.json](data/eight.json) or [nine.json](data/nine.json) has the form `[m, masks, weights, phases, angles]`. Bit $j$ of a word mask is the bit acted on by angle $j$, with $j=0$ least significant. Bit $i$ of `phases` is the exponent of $\mathrm i$ multiplying $\sqrt{w_i/(2m)}$. The second state uses the same amplitudes on the complementary masks. The 80 rows cover all positive divisors of their respective moduli.

In [extremes.json](data/extremes.json), `heavy` records fibres containing at least $n+1$ words. The pair `full` records the full-affine-rank fibres and `order` gives the order of the associated eigenvalue ratio. A record with `dimension` is one surviving type. Its graph is given by `equal` and `opposite` on the zero-based indices of `masks`. The list `signs` chooses one consistent set of products of the two amplitude phases. Different components can be rotated independently, modulo one common phase. The first example at order 110 is worked out on page 10.

## Rebuild the paper

The figure uses ReportLab. With ReportLab and pdfLaTeX installed, build in a temporary directory to keep the auxiliary files separate.

```sh
mkdir -p .lake/paper
cd .lake/paper
python ../../verification/figure.py
pdflatex -halt-on-error ../../paper.tex
```
