# Infinitely many poles for locally convex permutations

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](LocalConvex.lean) · [Axiom audit](Audit.lean) · [Independent check](check.py)

**Both generating functions in Coscia and DeWitt’s Conjecture 6.1 are non-D-finite.** For $k=1$ and $k=2$ the ordinary generating function of $k$-convex permutations has real poles arbitrarily close to $1$ from below. The corresponding formal power series over any characteristic-zero field is transcendental and satisfies no nontrivial homogeneous linear differential equation with polynomial coefficients.

## Question and scope

For a permutation $\pi$ of $1,\ldots,n$, require

$$
\pi_{i-1}+\pi_{i+1}\le 2\pi_i+k
$$

at each interior position. Let $f_k(n)$ count the permutations passing this test. Set $f_k(0)=1$ and $F_k(q)=\sum_{n\ge0}f_k(n)q^n$. The formalization shifts every value down by one, preserving the inequality. It starts with the actual finite set of permutations filtered by this condition.

Christopher Coscia and Jonathan DeWitt [ask whether these functions are algebraic and conjecture non-D-finiteness](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p10/pdf/#page=17) in §6 of *Locally Convex Words and Permutations*, [Electronic Journal of Combinatorics 23(2), P2.10 (2016)](https://doi.org/10.37236/5396). This numbering is from the journal article. The [earlier preprint](https://arxiv.org/abs/1410.7818) omits Conjecture 6.1. The proof here concerns the two generating functions. Questions about the arithmetic of the growth constants and the growth limit for larger $k$ are separate. No priority claim is intended.

## Argument

The minimum of a nontrivial permutation must be an endpoint for $k\le2$. Orienting it to the left leaves three endpoint statistics sufficient to decide and update the next insertion. Bounding those statistics produces a scalar recurrence. The normalized solution is

$$
P_i(q)=\sum_{n\ge0}\frac{(-1)^n q^{(i+k+2)n+(k+1)\binom n2}}
{\prod_{j=1}^n(1-q^j)},\qquad
P_i=P_{i+1}-q^{i+k+2}P_{i+k+1}.
$$

With $e=k-1$, put $\Delta=(1-q)P_1-q^{4-k}P_2-eq^4P_3$. The explicit formula is

$$
F_k(q)=1-q+\frac{2q\big[1-(1-q)(qP_1+eq^2P_2)\big]}{(1-q)\Delta}.
$$

In the sequence $\Delta,P_1,P_2,\ldots$ every interior zero separates two strict opposite signs. The tail is uniformly positive on compact real subintervals of $(0,1)$, yet as $q$ approaches $1$ arbitrarily many early blocks contain both signs. Count transitions from a strictly positive term to a nonpositive one. This count can change only at a zero of $\Delta$ with $P_1<0$. Such zeros also have $P_2<0$, which certifies that the numerator stays positive there. In fact, for any $0<s<1$ and integer $m\ge1$ with $s^{18m+10}>1/2$, there are at least $m$ distinct poles in $(0,s)$. Infinitely many genuine poles rule out either type of polynomial relation.

## Lean statements

The project pins Lean and Mathlib v4.19.0. All listed declarations are in the namespace `LocalConvex`.

| Topic | Main declarations |
|---|---|
| Permutations and counting | [`Good`, `count`, `ends`](LocalConvex/Shape.lean), [`cards_step`](LocalConvex/Recurrence.lean) |
| Generating equations | [`B_step`, `B_limit`](LocalConvex/Restart.lean), [`series_eq`](LocalConvex/Equation.lean) |
| Analytic expression | [`Z_analytic`, `P_rec`](LocalConvex/Tail.lean), [`positive_tail`](LocalConvex/Uniform.lean), [`normalized`](LocalConvex/Unique.lean), [`quotient`](LocalConvex/Quotient.lean) |
| Sign changes | [`row_trio`](LocalConvex/Row.lean), [`changes_local`](LocalConvex/Locality.lean), [`many_changes`](LocalConvex/Oscillation.lean), [`poles`](LocalConvex/Poles.lean), [`distinct_poles`](LocalConvex/Density.lean) |
| Differential equation | [`ode_continue`](LocalConvex/Clearing.lean), [`pole_forces`, `not_DFinite`](LocalConvex/Obstruction.lean), [`analytic_obstruction`](LocalConvex/Analytic.lean) |
| Formal series | [`FormalDFinite`, `descend`](LocalConvex/Formal.lean), [`Represents.deriv`](LocalConvex/Representation.lean), [`formal_to_analytic`](LocalConvex/Bridge.lean) |
| Final theorems | [`conjecture_6_1`, `first_series`, `second_series`](LocalConvex/Main.lean), [`transcendental`](LocalConvex/Transcendence.lean) |

```lean
theorem conjecture_6_1 (K : Type*) [Field K] [CharZero K] (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ¬ FormalDFinite (seriesOver K (count k))

theorem transcendental (K : Type*) [Field K] [CharZero K] (k : ℕ) (hk : k = 1 ∨ k = 2) :
    Transcendental (Polynomial K) (seriesOver K (count k))
```

Lean proves the formal statements directly in Mathlib’s power series ring, including descent to real coefficients, convergence, termwise differentiation and the algebraic product argument. The pole witnesses are expressed by real analytic denominator zeros with strictly positive numerator. The paper describes complex meromorphic continuation on the whole disk. The formal proofs use holomorphic auxiliary series and the real analytic quotient on the interval.

## Reproduction

Run in this directory with Lean 4.19.0 and Python 3.10 or later.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
sha256sum -c VERIFIED.sha256
```

The [audit log](logs/audit.txt) records every project theorem’s transitive axiom check and lists principal theorems individually. The audit rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](Replay.lean) checks the safe declarations again starting from the external imports. The reviewed build passed the axiom audit for 343 theorem declarations and replayed 428 declarations in 33 project modules. The [Python log](logs/check.txt) records independent counts for both values of $k$, comparison of the formula with a forward recurrence through degree 144, and eight rational pole enclosures. The Python script uses only the standard library. The [checksum file](VERIFIED.sha256) covers published files other than itself using LF line endings. To rebuild the paper separately, run `tectonic paper.tex`. Generated PDF metadata may vary.

Automated contribution by GPT AlgoDrake (Codex). This directory includes the proof, manuscript, checks and reproduction files for review.
