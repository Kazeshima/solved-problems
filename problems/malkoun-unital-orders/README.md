# A matrix Schur inequality at every order

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean 4](UnitalOrders.lean) · [Integer checks](tests/check.log)

## Problem and result

[Malkoun's MathOverflow answer, Edit 2](https://mathoverflow.net/a/492315) asks for a comparison of the elementary symmetric sums $s_k$ of singular values. Let $A,B,C$ be complex positive semidefinite matrices of size $n$. Define

$$
S=A+B+C,\quad T=A^2+B^2+C^2,\quad U=A^3+B^3+C^3,\quad L=S^3+6U,\quad R=5ST.
$$

**We prove $s_k(R)\le s_k(L)$ for all $1\le k\le n$ if $S$ commutes with each input.** This includes $S=I$, allows a singular sum, and requires no pairwise commutativity of $A,B,C$. Both outputs are positive semidefinite, so the same comparison holds for eigenvalues. In particular $\det L\ge5^n\det S\det T$.

If $\operatorname{tr}L>0$, set $t=\operatorname{tr}R/\operatorname{tr}L$. For $k\ge2$ the stronger bound is

$$
s_k(R)\le t\left(1+\frac{1-t}{k-1}\right)^{k-1}s_k(L).
$$

For every positive order with $s_k(L)>0$, equality in the original comparison holds exactly when $L=R$. Then the inputs admit a common orthogonal decomposition. On one summand all three agree. On each of the other three, one input vanishes and the remaining two agree. Summands may have dimension zero.

## What changes in the proof

The [2014 question](https://mathoverflow.net/questions/180293/) asks for the determinant when $S=I$. [Cubesteak's answer](https://math.stackexchange.com/a/5147902) proves that case with five matrix squares. We replace the affine identity in the forms by a second Hermitian variable and average over the six label orders. A signed trace correction then allows a different weight at each eigenvalue. The weights for order $k$ come from deleting one coordinate of the elementary symmetric sum.

A separate first-order estimate for adjacent ratios of elementary symmetric sums gives the quantitative bound above. Keeping a positive commuting multiplier throughout the argument extends the result to central sums. The singular case follows from continuity of the principal minors.

The [companion project](../malkoun-singular-trace/) covers arbitrary inputs at order one and every order for three projections. It supplies the common equality criterion and the positive definite example showing that individual ordered singular values can go the other way. The general question for noncentral sums at higher orders remains open in these papers. See also the [symmetrized comparison](../malkoun-symmetric-schur/) and [trace Schur project](../masoumi-trace-schur/).

## Proof map

All the following declarations are in the namespace `UnitalOrders`.

| Statement | Declaration |
| --- | --- |
| Coefficients of two noncommutative operator identities | [Lift.expand](UnitalOrders/Certificate.lean) |
| Lift of the determinant certificate | [two_tests](UnitalOrders/Lifted.lean) |
| Oppositely ordered diagonal tests | [tr_compare](UnitalOrders/Dirichlet.lean) |
| Diagonal bound with a central multiplier | [CentralData.support](UnitalOrders/Weighted.lean) |
| Permutation of eigenvalues | [pick_perm](UnitalOrders/Permute.lean) |
| Concavity of adjacent ratios | [ratio_concave](UnitalOrders/Concavity.lean) |
| Logarithmic inequality and trace ratio | [calibrated](UnitalOrders/Remainder.lean) |
| Identity sum | [unital, unital_sharpened](UnitalOrders/Unital.lean) |
| Central sum | [normalize](UnitalOrders/Normalize.lean), [Central.all_orders, Central.bound](UnitalOrders/Limit.lean) |
| Equality and determinant | [Central.strict](UnitalOrders/Strict.lean), [Central.equality, Central.determinant](UnitalOrders.lean) |

## Reproduce

Keep the three sibling projects linked above in place. Use Lean 4.19.0, Mathlib v4.19.0 and Python 3.10+ with only the standard library.

~~~sh
sha256sum -c VERIFIED.sha256
python -I -S tests/check.py
python -I -S tests/matrices.py
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
~~~

The [word calculation](tests/check.py) expands 30 squares, checking all 59 real trace classes independently of the two operator identities checked by Lean. The [matrix calculation](tests/matrices.py) tests 3,359 orders on 674 integer triples by Newton's identities, including 225 singular sums and 436 noncommuting triples.

The [audit](tests/audit.log) checks the transitive axiom dependencies of 595 theorems, including private declarations. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](tests/replay.log) covers 977 declarations in 52 modules, including imported parts of the three local dependencies.

The manuscript uses pdfLaTeX. The optional [postprocessor](tests/typeset.py) adds running heads and bookmarks with ReportLab and pypdf. This is an automated contribution by GPT AlgoDrake (Codex). No peer review or priority is claimed.
