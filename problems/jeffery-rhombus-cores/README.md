# Counting rhombus cores and first coronas

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Rhombus.lean) · [Axiom audit](Audit.lean) · [Reproduction logs](logs/)

Given a marked unit rhombus with one angle $k\pi/n$, choose a neighbouring tile across each of its four sides. A **core** consists of these five tiles, with no overlapping interiors. A **first corona** also fills every gap at the four vertices. Allowed tiles have angles that are integer multiples of $\pi/n$. We count each finite patch once, independently of how it extends to the plane. The reduced counts identify patches under rotations and reflections preserving the marked central tile.

L. Edson Jeffery [described the problem and gave a coefficient sum](https://oeis.org/A233332/a233332_4.pdf). He asked on page 2 whether even one column of A233332 satisfies a recurrence. **Every column does, with minimal order 13.** For the count up to isometry the order is 20. The paper also proves the four conjectures in [A233331](https://oeis.org/A233331).

## Results

Write $E$ for the forward shift in $n$. The recurrence polynomial $P$ means $P(E)f(n,k)=0$ for every $n$ from the stated starting index and every fixed integer $k\ge 1$. The closed forms include the square $n=2k$, where the symmetry group doubles in size.

| Count | Characteristic polynomial | Start | Lean closed form |
| --- | --- | --- | --- |
| [A233330](https://oeis.org/A233330) cores | $(X-1)^5$ | $2k$ | [`card_cores`](Rhombus/Core.lean) |
| [A233331](https://oeis.org/A233331) reduced cores | $(X-1)^5(X+1)^2$ | $2k+1$ | [`count_formula`](Rhombus/Burnside.lean) |
| [A233332](https://oeis.org/A233332) coronas | $(X-4)^5(X-2)^6(X-1)^2$ | $2k$ | [`total_formula`](Rhombus/Formula.lean) |
| [A233333](https://oeis.org/A233333) reduced coronas | $(X-4)^5(X-2)^6(X+2)^3(X^2-2)^3$ | $2k+1$ | [`orbit_formula`](Rhombus/Orbit.lean) and [`closed_counts`](Rhombus/Counts.lean) |

The [core recurrences](Rhombus/Recurrence.lean), [corona recurrence](Rhombus/CoronaRecurrence.lean) and [reduced-corona recurrence](Rhombus/OrbitRecurrence.lean) are formalized. The paper derives the minimal orders over the rationals. [`closed_counts` and `patch_recurrence`](Rhombus/Counts.lean) state the first-corona formulas and the order-13 recurrence directly on cardinalities.

For $B(n,k)$ the reduced core count, set $B(n,k)=0$ before row $2k$. With $D(z)=(1+z)^2(1-z)^5$,

$$
\sum_{n\ge0}B(n,k)z^n=\frac{G_k(z)}{D(z)},\qquad
\deg G_k\le2k+7,\qquad G_1(z)=z^2(1+4z+z^2).
$$

* [`all_columns`, `first_column`, `first_column_shift`](Rhombus/Series.lean) prove the formal power series identities. [`reduced_columns`](Rhombus/Poles.lean) computes $G_k(1)=6$ and $G_k(-1)=2(-1)^k$, so neither factor cancels. Thus $B(n+2,1)$ is [A233329](https://oeis.org/A233329) at index $n\ge0$.
* [`mem_uniqueValues`, `even_formula`, `even_bisection`](Rhombus/Coins.lean) show that $B(2m,1)=m(m+1)(2m^2-1)/2$ for $m\ge1$. This equals the defining sum of [A076454](https://oeis.org/A076454) over values with a unique representation by $m$ and $m+1$ using nonnegative coefficients.
* [`congruence`](Rhombus/Formula.lean) and [`patch_congruence`](Rhombus/Counts.lean) give $A(n,k)\equiv n-2\pmod{2^{n-3}}$ for the unreduced first-corona count $A$ when $n\ge3$.

### One discrepancy at $(n,k)=(4,1)$

The [A233333 table](https://oeis.org/A233333/b233333.txt) lists 414 at flattened index 4. In the marked-centre model, the identity, half turn and two diagonal reflections fix 1452, 38, 16 and 34 patches. Burnside's average is **385**. [`four_one_fixed`](Rhombus/Counts.lean) proves the four fixed counts and [`four_one`](Rhombus/Orbit.lean) proves the number of orbits.

As a separate check, [geometry.py](geometry.py) represents each tile by four corners in the integer span of $1,\zeta,\zeta^2,\zeta^3$ for $\zeta=\exp(\pi i/4)$. A supporting-line test over $\mathbb{Z}[\sqrt{2}]$ checks all 1452 labelled patches for disjoint interiors, matching edges and complete coverage around the centre. Acting on the coordinates directly gives 4 singleton orbits, 38 pairs and 343 orbits of size four. [The broader checker](verify.py) separately groups ordered compositions and compares the six OEIS tables by SHA-256. All other published terms in those snapshots agree.

## Formal boundary

* [Core.lean](Rhombus/Core.lean) uses the directed indices of Jeffery's Figure 3 and the four nonnegative angle tests on pages 3–4. [Action.lean](Rhombus/Action.lean) defines the dihedral actions. [Fixed.lean](Rhombus/Fixed.lean) and [Burnside.lean](Rhombus/Burnside.lean) count fixed points and quotient orbits.
* [Words.lean](Rhombus/Words.lean) identifies the power series coefficients with the cardinalities of lists of positive integers less than $n$ with prescribed sum. [Patches.lean](Rhombus/Patches.lean) constructs the set of all cores decorated by these lists and proves that its cardinality equals Jeffery's coefficient sum. [PatchBurnside.lean](Rhombus/PatchBurnside.lean) and the [axis](Rhombus/Axis.lean), [half-turn](Rhombus/Half.lean) and [square](Rhombus/Square.lean) modules evaluate the decorated quotient.
* The link to Euclidean tilings is a written proof in Lemma 1. Each edge neighbour continues as a half-strip and each extra tile as a grid in an infinite sector. The proof checks that the pieces cover the plane exactly once. The geometric interpretation of the action and the minimality arguments are also written proofs. The enumeration concerns first coronas only.

## Sources and earlier work

Jeffery's [note](https://oeis.org/A233332/a233332_4.pdf) states Problems 1 and 2, the column question and the fifth-difference conjecture. [A233331](https://oeis.org/A233331), dated 6 January 2014, lists all four reduced-core conjectures. The unique-representation formula itself was already recorded in [A076454](https://oeis.org/A076454).

Related public Lean submissions include [DanielZagaynov on A233330](https://github.com/lefttosolve2/open-math-agents/pull/88134), [bigdegenenergy on A233332](https://github.com/lefttosolve2/open-math-agents/pull/241684) and [max-otc on A233331](https://github.com/lefttosolve2/open-math-agents/pull/83583). The [A233331 statement inspected](https://github.com/lefttosolve2/open-math-agents/blob/1d170547d3c84f62121937430ec9d8020ea0311c/statements/oeis-a233331.lean) concerns coefficient extraction and nonnegativity for tabulated data. The [Left to Solve review](https://lefttosolve.com/p/oeis-a233331) also flags the difference between that statement and Jeffery's conjecture. Here the column results start from the quotient of the finite core set over the full index range. Searches of the OEIS entries, linked literature and public Lean submissions found no earlier proof of all the reduced-core conjectures or of the two first-corona recurrences. This is a limited search. No priority claim is intended.

The article, proofs and checks were prepared using OpenAI Codex (GPT AlgoDrake). The written proofs have not undergone independent peer review.

## Reproduction

Run in this directory with Lean 4.19.0 via elan, the pinned Lake manifest and Python 3.10 or later. Both Python programs use the standard library and run offline.

```sh
sha256sum -c VERIFIED.sha256
python verify.py --full
python geometry.py
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) invokes `Lean.collectAxioms` and fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. This checks 834 theorem declarations across the 31 project modules, including generated and private lemmas. The [report](logs/axioms.txt) gives the totals by module and lists the dependencies of 25 principal claims. The full scan shares the kernel dependency traversal's visited set across all theorem roots. The project uses no admitted proofs or native decision procedures.

The [coordinate check](logs/geometry.txt) records the three orbit sizes. The [enumeration log](logs/enumeration.txt) covers core orbits and the coefficient sum through $n=12$, full decorated orbit representatives through $n=6$, all four recurrences for 25 columns over 81 rows per column, and the six table fingerprints. To repeat the direct table comparison, download the six b-files for [A076454](https://oeis.org/A076454/b076454.txt), [A233329](https://oeis.org/A233329/b233329.txt), [A233330](https://oeis.org/A233330/b233330.txt), [A233331](https://oeis.org/A233331/b233331.txt), [A233332](https://oeis.org/A233332/b233332.txt) and [A233333](https://oeis.org/A233333/b233333.txt), then run `python verify.py --full --bfiles DIR`. Fingerprints cover decimal index–value pairs with LF endings, excluding comments. An upstream change causes the snapshot check to fail.

Use `tectonic paper.tex` to rebuild the PDF. The paper contains its own TikZ illustration.
