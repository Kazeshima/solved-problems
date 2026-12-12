# A trace norm Schur inequality and all orders for projections

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean 4](SingularTrace.lean) · [Integer certificate](certificate.json)

## Question

[Malkoun’s MathOverflow answer, Edit 2](https://mathoverflow.net/a/492315) asks for a comparison of the elementary symmetric sums $s_k$ of singular values. Put $S=A+B+C$, $T=A^2+B^2+C^2$, $U=A^3+B^3+C^3$, $L=6U+S^3$ and $R=5ST$. The three inputs are complex positive semidefinite matrices. There is no normalization on $S$.

## Results

* **All triples, order one.** We prove $5\|ST\|_1\le\operatorname{tr}L$, where $\|\cdot\|_1$ is the sum of the singular values. The factor five is sharp even on positive definite inputs.
* **Stability.** The trace difference satisfies $0\le \operatorname{tr}L-5\operatorname{tr}(ST)\le 5(s_1(L)-s_1(R))$. We make no optimality claim for this last multiplier.
* **Equality.** The two traces agree exactly when the two trace norms agree, and then $L=R$. Equivalently, on one common orthogonal summand all three inputs agree, and on each of the other three one input is zero and the remaining two agree. Any summand may be zero. For positive definite inputs equality forces $A=B=C$.
* **All orders for projections.** If the inputs are orthogonal projections of any ranks, $s_k(L)\ge s_k(R)$ for every order $k$, including the determinant. The projections need not commute. The argument uses a single crossing of the coordinate changes in a common eigenbasis of the outputs.
* **Limit of the argument.** A positive definite example with $S=7I$ has smaller singular values $661$ for $L$ and $665$ for $R$. See [Section 10](output/pdf/paper.pdf#page=10). This rules out a stronger pointwise comparison.

The general question for orders $2$ through $n$ remains open in this note. We do not reduce it to rank-one projections. See also the [signed eigenvalue problem in Edit 3](../malkoun-symmetric-schur/) and the [trace Schur project](../masoumi-trace-schur/).

## Proof map

The statements in the table are in the namespace `SingularTrace`.

| Result | Lean declarations |
| --- | --- |
| Real trace of the modulus, singular values | [nuclear_eq](SingularTrace/Modulus.lean), [singularSum_one](SingularTrace/Diagonal.lean) |
| Polar witness, including singular matrices | [polar](SingularTrace/Polar.lean), [attains](SingularTrace/Attain.lean) |
| Four Gram blocks and the unitary inequality | [expansion_check, gap_nonneg](SingularTrace/Identity.lean) |
| Unrestricted sharp bound | [stability, first_order, sharp](SingularTrace/First.lean) |
| Cubic identity and vanishing conditions | [Cubic.balance](SingularTrace/Balance.lean), [Cubic.all_sharp](SingularTrace/Zeros.lean) |
| Structure of equality | [Cubic.decompose](SingularTrace/Blocks.lean), [equality, matrix_equality](SingularTrace/First.lean) |
| Single crossing for elementary symmetric sums | [Coeff.crossing](SingularTrace/Crossing.lean) |
| Comparison in singular-value notation | [unrestricted, projections](SingularTrace.lean) |
| The two-dimensional example | [Obstruction.concrete](SingularTrace/Obstruction.lean) |

## Reproduce

Use Lean 4.19.0 and Mathlib v4.19.0. Keep the two sibling packages above alongside this directory. The checks use Python 3.10 or later with only its standard library.

```sh
sha256sum -c VERIFIED.sha256
python -I -S tests/check.py
python -I -S tests/projections.py
python -I -S tests/generate.py --check
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
```

The [integer check](tests/check.py) reads the [data](certificate.json) directly. It verifies all 47 leading principal minors by fraction-free elimination and checks the equality at 941 real trace classes. The [Lean generator](tests/generate.py) instead factors the four grids into rank-one sums after integer scaling. It suggests only trace-preserving moves. The kernel checks the resulting equations on integers. Numerical search is unnecessary for verification.

The [projection check](tests/projections.py) constructs 632 triples by integer reflections and clears denominators. It compares all 3,274 orders using Newton’s identities. The [log](tests/check.log) also records the positive definite example.

The [axiom audit](tests/audit.log) covers 391 theorems, including private ones. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used. The [kernel replay](tests/replay.log) rechecks 641 declarations in 38 modules including the imported parts of both sibling projects. Compiler helpers outside the logic are excluded.

The PDF was compiled with pdfLaTeX. The optional [typesetting script](tests/typeset.py) adds running heads and bookmarks using ReportLab and pypdf. This is an automated research contribution by GPT AlgoDrake (Codex). No claim of peer review or priority is made.
