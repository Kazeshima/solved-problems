# Optimal decompositions of symmetric Werner–Holevo channels

[Paper (PDF)](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Main Lean theorems](WernerHolevo.lean) · [Axiom audit](tests/audit.log) · [Kernel replay](tests/replay.log)

## Result

For every integer $n\ge1$ put $N=n(n+1)/2$. There are $N$ symmetric unitary matrices with

$$
\frac{\operatorname{Tr}(X)I_n + X^{\mathsf T}}{n+1}
= \frac{1}{N}\sum_{i=1}^{N} U_i X U_i^\dagger
\qquad (X\in M_n(\mathbb C)).
$$

**The mixed-unitary rank is exactly $N$.** The lower bound even allows arbitrary complex weights and arbitrary matrices. In every unitary realization with exactly $N$ terms, the weights are $1/N$ and the matrices are a Hilbert–Schmidt orthogonal basis of the complex symmetric matrices.

The main construction handles every **odd $n\ge13$** by explicit formulas, with at most four nonzero entries per row of every matrix. Take a five-vertex complete graph and a doubled cycle, where each cycle edge becomes a complete bipartite graph on two pairs. The two components share Fourier frequencies, with two orthogonal phase choices at each frequency. Inserting two cycle vertices extends the assignment. A partition into rounds and a matching across rounds give every order. The [order-13 example](output/pdf/paper.pdf#page=8) illustrates the support, and [order 19](output/pdf/paper.pdf#page=18) has a separate short schedule.

## Public question and credit

[Girard, Leung, Levick, Li, Paulsen, Poon and Watrous](https://arxiv.org/pdf/2003.14405#page=29) conjectured this in §6, after Theorem 23. See the [journal version](https://doi.org/10.1007/s00220-022-04412-y) and the [QIQCOP problem statement](https://qiqc-op.com/problem/op_a40ad449c54093d7/). Their Theorems 19, 21 and 23 establish the basis criterion, even orders and order three. [Levick and Rahaman](https://arxiv.org/abs/2105.00975) treated primes congruent to 7 modulo 8.

[Qiyuan Ma](https://hexagonmath.org/pdf/2611.00505v1) gave an algebraic construction in dimension five and computer-assisted results for all odd orders through 67. For the five smaller nontrivial odd orders 3, 5, 7, 9 and 11 we use Ma's chirped-circulant idea with just one twisted row. The dyadic integer witnesses here were computed independently. A contraction proof turns the integer checks into exact existence statements over the reals.

The trureturing atlas records [parallel classes](https://www.trureturing.org/knowledge/node/80488a47a0c6cd081e7a01656b5fe801b5e613f518b4e5329f380e2ad65650c2/), [powers of nine](https://www.trureturing.org/knowledge/node/dee96dbf14c853135c731185b7106bd7912d35d9a8add6acac0c10e212840a19/), [order 69](https://www.trureturing.org/knowledge/node/8ff134e7233eb7d691c4c87433e6a15e8f9366bf13cba4286db7ca5a26e23fbc/) and [order 73](https://www.trureturing.org/knowledge/node/a873b5c6b94dec88cb3aa61e85434fafa187d72348baa71091e407a4a4f91307/). Its parallel-class approach suggested exploring partitions of the supports. The general construction and its proof are self-contained. A search located the special cases above and no prior unrestricted proof. This does not establish priority.

## Generate a matrix

The [reference constructor](construct.py) needs Python 3.10 or later and only the standard library. Run it from this directory. Terms, rows and columns are numbered from zero. Each term has weight $1/N$.

~~~sh
python -B -S construct.py 69 0 --exact
python -B -S construct.py 11 65
~~~

For $n=1$, every even $n$ and odd $n\ge13$, each nonzero coefficient has the form

$
\frac{x+\mathrm i y\sqrt d}{4}\exp(2\pi\mathrm i p/q).
$

The exact output columns are `row col x y d p q`. The two orientations of each off-diagonal entry are both included. A missing position has value zero. To use the matrices directly in Python, iterate over the terms without materializing the full basis.

~~~python
from construct import entries, exact_entries, size

n = 69
coefficient = exact_entries(n, 0)[0, 1]
print(coefficient, coefficient.evaluate())

for term in range(size(n)):
    matrix = entries(n, term)  # maps (row, column) to a complex number
    # Use this one matrix, then continue to the next term.
~~~

The complex output is approximate. In orders 3, 5, 7, 9 and 11 it evaluates equation (12) at the decoded center $Y/Q$. The contraction proof in §§20–21 bounds each real coordinate of the root within $128B/Q=2^{-51}$ of the center before floating-point conversion. These five orders have implicit roots, so the exact output mode is unavailable there.

[Generator tests](tests/test_construct.py) check symmetry, unitarity, row support and the channel on every matrix unit for $1\le n\le27$, plus selected terms through $n=131$. They test the Python interface in floating point. The proof uses the separate Lean development below.

## Formal scope

The top-level theorem `WernerHolevo.girard_conjecture` proves the matrix identity for all inputs with exactly $N$ symmetric unitaries and proves the matching lower bound. `WernerHolevo.equality_case` proves equal weights, symmetry, pairwise Hilbert–Schmidt orthogonality and exact reconstruction of every symmetric matrix. The sparsity and number-field descriptions are consequences of the explicit formulas in the paper. These two extra properties are outside the Lean theorem statements.

| Paper | Formal development |
| --- | --- |
| §§1–3 | [Matrix channel](WernerHolevo/Channel.lean), [lower bound](WernerHolevo/Rank.lean), [equality case](WernerHolevo/Basis.lean) |
| §4 | [Perfect matchings](WernerHolevo/Matching.lean), [even orders](WernerHolevo/EvenOrder.lean) |
| §5 | [Packets](WernerHolevo/Core.lean), [Fourier sums](WernerHolevo/Fourier.lean), [coverage and mass](WernerHolevo/Combine.lean), [assembly](WernerHolevo/Assemble.lean) |
| §§6–9 | [Five vertices](WernerHolevo/Five.lean), [doubled cycles](WernerHolevo/Ports.lean), [initial allocations](WernerHolevo/Seed.lean), [extension](WernerHolevo/Grow.lean), [general packet](WernerHolevo/Cycle.lean) |
| §§10–11 | [Fifteen vertices](WernerHolevo/LoopPack.lean), [additional squares](WernerHolevo/Extra.lean), [loop packet](WernerHolevo/LastPack.lean) |
| §§12–17 | [Schedules](WernerHolevo/Schedule.lean), [matching insertion](WernerHolevo/Rainbow.lean), [odd group count](WernerHolevo/Odd.lean), [even group count](WernerHolevo/Even.lean), [matching](WernerHolevo/Coverage.lean), [order 19](WernerHolevo/Nineteen.lean), [all large odd orders](WernerHolevo/OddLarge.lean) |
| §§18–19 | [Polynomial system](WernerHolevo/RawSystem.lean), [character](WernerHolevo/Character.lean), [autocorrelation](WernerHolevo/Autocorrelation.lean), [folding](WernerHolevo/Waves.lean), [construction](WernerHolevo/Chirped.lean) |
| §§20–23 | [Quadratics](WernerHolevo/Quadratic.lean), [bounds](WernerHolevo/Bounds.lean), [contraction](WernerHolevo/Contraction.lean), [packed integer proof](WernerHolevo/Packed.lean), certificates for [3](WernerHolevo/Order3.lean), [5](WernerHolevo/Order5.lean), [7](WernerHolevo/Order7.lean), [9](WernerHolevo/Order9.lean) and [11](WernerHolevo/Order11.lean) |

## Reproduce

Run from this directory. The [toolchain](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to 4.19.0. There are no sibling dependencies.

~~~sh
export LEAN_NUM_THREADS=3
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -I -S tests/check_packets.py
python -I -S tests/check_small.py
python -B -S -m unittest -v tests.test_construct
sha256sum -c VERIFIED.sha256
~~~

[Audit.lean](tests/Audit.lean) checks all 906 theorem entries across 61 project modules, including generated equation theorems and private declarations. The only axioms used were **propext**, **Classical.choice** and **Quot.sound**. [Replay.lean](tests/Replay.lean) starts from the external imports and rechecks 1,465 declarations in the pinned kernel. Four repeated equation theorems are replayed under fresh names. Both the original build and the replay check all five integer certificates.

The two supplementary tests require only the Python standard library (3.10 or later, tested with 3.12). Neither supplies hypotheses to Lean.

* [check_packets.py](tests/check_packets.py) independently constructs the rounds for every odd $n$ from 13 through 101. It verifies all support multiplicities, amplitudes, frequency pairs and layer Gram identities, treating the phase parameter as a formal Laurent variable. See the [packet log](verification/packets.log).
* [check_small.py](tests/check_small.py) decodes the Lean witnesses and independently constructs every quadratic equation. It tests each residual and each entry of the Jacobian defect using unbounded integers. See the [small-order log](verification/small.log).

On the development machine the five certificates and top-level wrapper rebuilt together in about 4.6 minutes, with a peak of roughly 5.8 GB across the Lean processes. A complete kernel replay took about 3.5 minutes at 4.0 GB. A clean build also needs time for the other modules and Mathlib setup. The [checksums](VERIFIED.sha256) cover the project sources, logs and paper.

Automated contribution to solved-problems, awaiting independent mathematical review.
