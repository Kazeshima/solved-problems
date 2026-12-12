# Two trace conjectures for positive matrices

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Main theorems](TraceSchur.lean) · [Quintic certificate](quintic.json) · [Axiom audit](tests/Audit.lean)

Erfan Masoumi posed Conjectures 2 and 3 in the [22 July 2026 revision](https://mathoverflow.net/posts/499436/revisions) of [MathOverflow answer 499436](https://mathoverflow.net/a/499436). The original thread concerns a determinant problem. The two trace questions in that answer impose no constraint on the sum of the matrices.

## Conjecture 2 holds

For three Hermitian matrices of the same size put

$$
F_k(A,B,C)=\operatorname{Re}\operatorname{tr}
\left(\sum_{\rm cyc} A^k(A-B)(A-C)\right),
\qquad E=\frac12\sum_{\rm cyc}\lVert A-B\rVert_F^2 .
$$

The sums use the three cyclic orders of $(A,B,C)$. If $A,B,C\succeq tI$ and $t\ge0$, then

$$
F_k(A,B,C)\ \ge\ t^k E \qquad (k=1,2,3).
$$

This proves the conjecture, including the singular case at $t=0$. The coefficient is best possible. Take $A=B=(t+s)I$ and $C=tI$ in any positive dimension, with $s>0$. Then $E>0$ and equality holds. At $k=2$ even arbitrary Hermitian triples satisfy $F_2\ge0$.

| Part | Key idea | Lean source |
| --- | --- | --- |
| $k=1$ | Split $3A-(A+B+C)$ and its cyclic variants into orthogonal positive and negative parts. The sums of the two sets of parts agree. | [`schur_one`](TraceSchur/Cubic.lean) |
| $k=2$ | Twice the trace expression is the sum of three squared Frobenius norms. | [`quartic_identity`](TraceSchur/Quartic.lean) |
| $k=3$ | Split $4A-B-C$ and its cyclic variants. Five positive Gram matrices give an exact weighted sum of squares. | [`schur_three`](TraceSchur/Quintic.lean) |
| Sharp bound | Translate all three matrices by $tI$ and expand the powers. | [`schur_sharp`](TraceSchur.lean) · [`equal_pair`](TraceSchur/Shift.lean) |

**Beyond the proposed range.** A fixed rational triple in dimension two satisfies $F_k<0$ for every integer $k\ge5$. See [`Higher.fixed_counterexample`](TraceSchur/Higher.lean). This leaves $k=4$ undecided here.

### Inspecting the degree-five proof

The integer data in [quintic.json](quintic.json) are part of the proof. Section 4 of the paper defines the identity and gives a procedure for checking it. Every block has order at most ten. The [Python verifier](tests/check_quintic.py) performs rational elimination on all five Gram matrices, then collects coefficients modulo rotation, reversal and simultaneous relabelling. The 36 pivots are positive and the residual vanishes in all 167 word classes reached by the expansion.

The Lean proof uses a second route. It [checks an integer sum of outer products](TraceSchur/Quintic/Gram.lean) for each block in the full basis of two-letter words, [proves the word operations preserve the real trace sum](TraceSchur/Quintic/Words.lean), then [checks the entire coefficient identity](TraceSchur/Quintic/Identity.lean). The finite computations use `decide +kernel`. [Soundness](TraceSchur/Quintic/Combine.lean) and [the spectral substitution](TraceSchur/Quintic/Reduce.lean) hold in arbitrary finite dimension. Neither the numerical search nor its tolerance enters the proof. [The generator](tests/generate.py) translates the JSON into the six input files `Gram0.lean` through `Gram4.lean` and `Moves.lean`. Its output is checked inside Lean.

## Conjecture 3 fails

The proposed ordered-product inequality has gap

$$
\Delta_m=(m-1)\sum_i\operatorname{tr} A_i^m
+m\operatorname{Re}\operatorname{tr}(A_1\cdots A_m)-
\operatorname{tr}\left(\left(\sum_i A_i\right)\left(\sum_i A_i^{m-1}\right)\right).
$$

For every $m\ge8$, use the ordered list $U,V,U,D,\ldots,D$ with $m-3$ copies of $D$, where

$$
U=\begin{pmatrix}50&10\\10&2\end{pmatrix},
\quad V=\begin{pmatrix}36&-18\\-18&9\end{pmatrix},
\quad D=\begin{pmatrix}53&0\\0&27\end{pmatrix}.
$$

These matrices are positive semidefinite. At $m=8$ the gap is **−117,081,044,688**. The [Lean proof](TraceSchur/Suranyi.lean) computes the gap as a function of $m$ and proves strict negativity by induction for all $m\ge8$. The gap vanishes for $m=2$ and equals $F_1$ for $m=3$. The family makes no claim about lengths four through seven or an average over orderings.

Both counterexamples are strict. For each fixed exponent or length, a small positive scalar shift therefore also gives positive definite counterexamples. These continuity observations and the short reductions for $m=2,3$ are in the written argument. The Lean counterexamples use the stated positive semidefinite matrices.

## Verification

Run the following commands in this directory with Python 3.10 or later, elan and the checked-in manifest. The proof uses Lean and Mathlib v4.19.0. All four Python checks use the standard library. The direct product tests are finite cross-checks. The universal claims are proved in Lean.

```sh
sha256sum -c VERIFIED.sha256
python tests/check_quintic.py
python tests/generate.py --check
python tests/check_suranyi.py
python tests/check_exponents.py
lake exe cache get
lake build
lake env lean tests/Audit.lean
```

The [audit](tests/audit.log) displays the statements and checks the transitive axiom dependencies of all 282 theorems in the project modules, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The formal results use ordinary complex matrices and the unnormalised trace.

For a second kernel check, run `lake env lean --run tests/Replay.lean`. The [replay script](tests/Replay.lean) starts with the external dependencies, reads the 21 project modules in dependency order and resubmits their mathematical declarations to the Lean kernel. The [recorded run](tests/replay.log) rechecked 446 declarations. The script skips compiler-generated execution helpers and checks that any repeated equation theorem has the same type and proof as the first copy.

To rebuild the paper, run pdfLaTeX twice on [paper.tex](paper.tex) and pass the resulting PDF to `python tests/typeset.py paper.pdf` with `pypdf` and `reportlab` installed. This adds the running heads and navigation and writes [output/pdf/paper.pdf](output/pdf/paper.pdf).

This work was prepared with OpenAI Codex (GPT AlgoDrake) for the Solved problems project. It concerns the formulations linked above. No priority claim or independent peer review is implied.
