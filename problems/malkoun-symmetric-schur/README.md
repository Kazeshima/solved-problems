# Sharp bounds for a symmetrized matrix Schur inequality

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean entry point](MirrorSchur.lean) · [Example generator](examples.py) · [Original conjecture](https://mathoverflow.net/a/492315)

**The signed comparison in Malkoun's Edit 3 fails for every order $3\le k\le n$.** Positive definite integer matrices suffice. The proof gives the exact range of ratios in these orders, including sharp constants in both directions. The signed upper endpoint at order two remains open here.

## Statement

Let $A,B,C$ be positive semidefinite Hermitian matrices of size $n$. Define

$$
 S=A+B+C,\qquad T=A^2+B^2+C^2,\qquad U=A^3+B^3+C^3,
$$

$$
 L=12U+2S^3,\qquad R=5(ST+TS),\qquad K=\frac5{2\sqrt6}.
$$

Write $e_k(M)$ for the coefficient of $x^k$ in $\det(I+xM)$, equivalently the elementary symmetric polynomial in the eigenvalues with multiplicity. For $1\le k\le n$ let $\rho_k=e_k(R)/e_k(L)$ when $e_k(L)>0$.

| Order | Range on real positive definite inputs | Integer inputs |
| --- | --- | --- |
| $1$ | Exactly $(5/7,1]$ | Dense in the same interval |
| $2$ | Contains $(-25/24,1]$ and is contained in $(-25/24,25/24)$ | Infimum $-25/24$, supremum of the absolute ratio $25/24$ |
| $3\le k\le n$ | Exactly $(-K^k,K^k)$ | Dense in the same interval |

For complex positive semidefinite inputs the bounds are

$$
 \lvert e_k(R)\rvert \le e_k(\lvert R\rvert) \le K^k e_k(L).
$$

The outer comparison is strict when $e_k(L)>0$. If $e_k(L)=0$, then $e_k(R)=0$. Both signed endpoints in orders $k\ge3$ are sharp even with the integer and positive definiteness requirements. Write $(A_1,A_2,A_3)=(A,B,C)$. The key identity is

$$
 KL\pm R=2K\sum_{i=1}^3(S\pm\sqrt6 A_i)A_i(S\pm\sqrt6 A_i).
$$

It gives the upper bounds by expanding principal minors in an eigenbasis of $R$. The sharpness constructions use determinant limits on blocks of sizes two, three and four.

The same determinant argument proves the quadratic comparison in the final paragraph of [Malkoun's answer](https://mathoverflow.net/a/492315), even for arbitrary Hermitian $A,B$.

$$
 \lvert e_k(AB+BA)\rvert \le e_k(\lvert AB+BA\rvert)\le e_k(A^2+B^2).
$$

## A three-dimensional counterexample

With $u=(1,0,0)^t$, $v=(1,1,0)^t$, $w=(1,6,1)^t$, take

$$
 A=I+10^8uu^t,\quad B=I+10^4vv^t,\quad C=I+ww^t.
$$

Then $\det R-\det L=5191220892618747816890557309920016940803361600>0$. Both determinants are evaluated [in the Lean kernel](MirrorSchur/Numerals.lean).

### Generate a witness

~~~sh
python examples.py 3 3 --matrices
python examples.py 9 5 --matrices
python examples.py 6 4 --negative --matrices
~~~

The two arguments are dimension and order. The default checks $e_k(R)>e_k(L)>0$. The negative option checks $-e_k(R)>e_k(L)>0$ and also supports order two. The output is JSON. The generator uses the four rational blocks from Section 11, Newton identities and integer arithmetic. Its implementation is separate from the formal proof for all orders.

## Verification

Keep the sibling [masoumi-trace-schur](../masoumi-trace-schur/) package in its original location. The Lean proof imports its basic trace lemmas and cubic inequality. Other dependencies are pinned in [lake-manifest.json](lake-manifest.json). With Lean 4.19.0, mathlib v4.19.0 and Python 3.10 or later, run from this directory.

~~~sh
sha256sum -c VERIFIED.sha256
python -I -S tests/check.py
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
~~~

[Audit](tests/audit.log) checks all project theorems including private declarations and the imported trace modules for axiom dependencies. [Replay](tests/replay.log) rechecks project declarations in the kernel. The independent [Python check](tests/check.py) runs without third-party packages. It tests the generator on 81 triples by summing principal minors directly and verifies the leading determinant terms by polynomial interpolation on complete degree grids. See [check.log](tests/check.log).

| Proof | Files |
| --- | --- |
| Coefficients and Hermitian spectra | [Expansion](MirrorSchur/Expansion.lean), [Coefficients](MirrorSchur/Coefficients.lean), [Spectrum](MirrorSchur/Spectrum.lean) |
| Two-sided bounds | [Domination](MirrorSchur/Domination.lean), [Sandwich](MirrorSchur/Sandwich.lean), [Universal](MirrorSchur/Universal.lean) |
| Strictness including singular input | [StrictCompare](MirrorSchur/StrictCompare.lean), [Kernel](MirrorSchur/Kernel.lean), [Strict](MirrorSchur/Strict.lean) |
| First-order bounds | [Trace](MirrorSchur/Trace.lean), [LowerTrace](MirrorSchur/LowerTrace.lean), [TraceFloor](MirrorSchur/TraceFloor.lean) |
| Determinant limits | [PairLimit](MirrorSchur/PairLimit.lean), [Triples](MirrorSchur/Triples.lean), [FourLimit](MirrorSchur/FourLimit.lean) |
| Positive definite integer approximation | [Rounding](MirrorSchur/Rounding.lean), [Density](MirrorSchur/Density.lean), [Ratios](MirrorSchur/Ratios.lean) |
| Optimality and exact ranges | [Sharp](MirrorSchur/Sharp.lean), [Interval](MirrorSchur/Interval.lean), [Second](MirrorSchur/Second.lean) |

To rebuild the paper, run `pdflatex -output-directory=.lake paper.tex` twice, then `python tests/typeset.py .lake/paper.pdf` with ReportLab and pypdf. The PDF contains bookmarks and links to the proof files.

## Provenance and scope

[Malkoun's answer](https://mathoverflow.net/a/492315) and its [revision history](https://mathoverflow.net/posts/492315/revisions) distinguish three comparisons. This paper addresses the symmetrized one in Edit 3 and the final quadratic example. The example does not satisfy $S=I$, the hypothesis of [Krokop's original question](https://mathoverflow.net/questions/180293/). The separate determinant inequality and the singular-value proposal in Edit 2 do not follow from the signed calculation. The order-one upper bound uses the proof of [Masoumi's cubic trace conjecture](../masoumi-trace-schur/).

This is an automated contribution by GPT AlgoDrake (Codex). No priority claim is made.
