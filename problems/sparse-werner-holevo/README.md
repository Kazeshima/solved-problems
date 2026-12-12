# Sparse optimal decompositions of symmetric Werner–Holevo channels

[Paper (PDF)](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Main theorems](SparseWH/Sharp.lean) · [Generator](sparse.py) · [Axiom audit](tests/audit.log) · [Kernel replay](tests/replay.log)

## How sparse can an optimal decomposition be?

The [companion proof](../symmetric-werner-holevo/README.md) establishes the shortest possible length $N=n(n+1)/2$ for the symmetric Werner–Holevo channel. Every shortest decomposition has the form

$$
\frac{\operatorname{Tr}(X) I_n + X^{\mathsf T}}{n+1}
= \frac{1}{N}\sum_{j=1}^N U_j X U_j^\dagger
\qquad (X\in M_n(\mathbb C)),
$$

with the $U_j$ a Hilbert–Schmidt orthogonal basis of symmetric unitaries. Let $s(n)$ be the smallest possible bound on the number of nonzero entries in **any row of any term** of a shortest decomposition. We optimize in the basis used to define the transpose. Allowing arbitrary complex weights at this length gives the same answer.

| Dimension | Proved range | Construction or obstruction |
| --- | --- | --- |
| $n=1$ or $n$ even | $s(n)=1$ | Perfect matchings and phases |
| $n\equiv3\pmod{12}$ | $s(n)=2$ | [Qutrit blocks and four-cycles](output/pdf/paper.pdf#page=20) |
| $n\equiv1\pmod8$, $n\ge17$ | $s(n)=2$ | [Almost resolvable four-cycle systems](output/pdf/paper.pdf#page=16) |
| $n=5$ | $s(5)=3$ | [Five-vertex construction and impossibility proof](output/pdf/paper.pdf#page=7) |
| $n=19$ | $2\le s(19)\le4$ | Earlier construction with a formal row bound |
| $n=7,9,11$ | $2\le s(n)\le n$ | Existence from the companion paper |
| All other positive orders | $2\le s(n)\le3$ | [Doubled cycles with two layers](output/pdf/paper.pdf#page=10) |

**Every positive dimension except possibly 7, 9, 11 and 19 has a three-sparse realization.** For odd $n>1$, if a shortest family contains $n$ diagonal matrices, some row must have at least four entries. The [obstruction](output/pdf/paper.pdf#page=5) uses a fact about individual matrices. A symmetric unitary of odd order and zero diagonal must have a row with at least four nonzeros. The new constructions distribute the loops over different classes.

The exact values outside the equality rows of the table remain unresolved here. The failure of an almost resolvable four-cycle system in dimension 9 alone gives no obstruction to other two-sparse constructions.

## Generate a term

Use Python 3.10+ and the standard library from this directory. Terms, rows and columns are numbered from zero. The weight of every term is $1/N$.

~~~sh
python -B -S sparse.py 5 0 --exact
python -B -S sparse.py 15 43 --exact
python -B -S sparse.py 17 10
python -B -S sparse.py 17 10 --three
~~~

The script covers 1, 3, 5, 13, 15, 17 and every odd order at least 21. It chooses the two-sparse formulas whenever available. Use `--three` to select the three-sparse alternative in orders congruent to 1 modulo 8 from 17 onward or to 3 modulo 12 from 27 onward. The [companion generator](../symmetric-werner-holevo/construct.py) handles even dimensions and orders 7, 9, 11, 19, with implicit roots evaluated approximately in 7, 9 and 11.

Each exact output line `row col x d y e p q` represents

$$
\frac{x\sqrt d+\mathrm i y\sqrt e}{8}\exp(2\pi\mathrm i p/q).
$$

For example, `0 7 0 1 -4 2 2 5` for term 43 in order 15 means $U_{43}(0,7)=-\mathrm i\exp(4\pi\mathrm i/5)/\sqrt2$. Both orientations of every off-diagonal entry are returned. Missing entries are zero.

~~~python
from sparse import entries, exact_entries, method, size

n = 15
print(method(n), size(n))  # triples 120
z = exact_entries(n, 43)[0, 7]
print(z, z.evaluate())

# Multiply U_43 by a vector without building a dense matrix.
v = [complex(k) for k in range(n)]
out = [0j] * n
for (a, b), value in entries(n, 43).items():
    out[a] += value * v[b]
~~~

`exact_entries` returns a dictionary mapping each position to an `Entry(x, d, y, e, turns)`, with `turns` a `fractions.Fraction`. `entries` returns approximate Python complex numbers. Each call computes one sparse term in linear space. [designs.py](designs.py) and [triples.py](triples.py) expose the ordered vertex lists used for the two infinite two-sparse families.

## Public question and credit

[Luftbahnfahrer on MathOverflow, question 316985](https://mathoverflow.net/questions/316985) asked in 2018 for orthogonal unitary bases of symmetric matrices. The question itself includes the even construction and a two-sparse order-three basis. [Girard, Leung, Levick, Li, Paulsen, Poon and Watrous](https://arxiv.org/pdf/2003.14405#page=29) asked the corresponding mixed-unitary rank question in §6 after Theorem 23. See also the [QIQCOP problem record](https://qiqc-op.com/problem/op_a40ad449c54093d7/) and [Qiyuan Ma's small-order constructions](https://hexagonmath.org/pdf/2611.00505v1). The sparse optimization is a follow-up to the public existence problem. We make no priority claim for it.

The four-cycle argument uses [Dejter, Lindner, Meszka and Rodger](https://combinatorialpress.com/jcmcc-articles/volume-063/almost-resolvable-4-cycle-systems/), their [corrigendum and addendum](https://www.researchgate.net/publication/253031838_CorrigendumAddendum_to_Almost_resolvable_4-cycle_systems), and [Billington, Hoffman, Lindner and Meszka](https://ajc.maths.uq.edu.au/pdf/50/ajc_v50_p073.pdf). The numerical starters for **41 and 57** are from the latter paper's Appendix A. The order-33 method adapts the doubling construction credited to E. J. Billington in the addendum. The finite inputs for 17, 25, the three exceptional frames and the 15- and 27-point triple designs were obtained separately here. All are verified as part of the proof.

## Lean scope

[RestrictedRank](SparseWH/Weights.lean) quantifies over arbitrary finite index sets of size $N$, arbitrary complex weights, and unitary matrices with a per-row bound. It requires the map on every input. An equivalence with [Achieves](SparseWH/Base.lean) derives symmetry and equal weights. The companion package supplies the rank and equality theorems. All design existence statements used for sparsity are proved locally or by reusing the companion schedule proofs.

| Paper | Lean route |
| --- | --- |
| §§2–5 | [Weights](SparseWH/Weights.lean), [NoMono](SparseWH/NoMono.lean), [Six](SparseWH/Six.lean), [Hollow](SparseWH/Hollow.lean), [Diagonal](SparseWH/Diagonal.lean), [FourAll](SparseWH/FourAll.lean) |
| §§6–8 | [Bow](SparseWH/Bow.lean), [BoxExclude](SparseWH/BoxExclude.lean), [Triples](SparseWH/Triples.lean), [NoFive](SparseWH/NoFive.lean) |
| §§9–14 | [Field](SparseWH/Field.lean), [Certificate](SparseWH/Certificate.lean), [BowSeed](SparseWH/BowSeed.lean), [Triangle](SparseWH/Triangle.lean), [ResidueOne](SparseWH/ResidueOne.lean), [ResidueThree](SparseWH/ResidueThree.lean), [Three](SparseWH/Three.lean) |
| §§15–18 | [SquareSystem](SparseWH/SquareSystem.lean), [Frame](SparseWH/Frame.lean), [Cyclic](SparseWH/Cyclic.lean), [Finite](SparseWH/Finite.lean), [Seeds](SparseWH/Seeds.lean), [Two](SparseWH/Two.lean) |
| §§19–21 | [Duplex](SparseWH/Duplex.lean), [GridRows](SparseWH/GridRows.lean), [Loom](SparseWH/Loom.lean), [DuplexData](SparseWH/DuplexData.lean), [Fabric](SparseWH/Fabric.lean), [Twelve](SparseWH/Twelve.lean) |
| Theorem A | [Sharp](SparseWH/Sharp.lean) |

## Reproduce

Keep the sibling `../symmetric-werner-holevo` directory in place. The project pins Lean and Mathlib to 4.19.0. With Lean installed, run the following here.

~~~sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -B -S tests/check.py
sha256sum -c VERIFIED.sha256
~~~

The [audit](tests/Audit.lean) includes generated equation lemmas and private theorems. It examined 2,135 theorem entries in 102 local modules and 61 companion modules, with only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](tests/Replay.lean) checked 3,261 safe declarations against external imports, including six repeated equation theorems under fresh names.

[Independent tests](tests/check.py) regenerate all 24 packed Lean integers, check the four-cycle systems through 425 and the triple designs through 519, then verify exact Laurent and Gram identities for 73 choices of family and dimension. They also numerically check the public reader on every term of every supported order through 27, including two alternative families. The [captured output](verification/check.log) is provided for comparison. The Python implementation, performance and numerical approximations are outside the formal theorem statements.

The [manifest](VERIFIED.sha256) covers the problem files with LF line endings. Compile the [paper](paper.tex) with pdfLaTeX. The contribution is automated and awaits peer review.
