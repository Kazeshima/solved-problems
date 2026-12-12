# Pauli periodicity and coherent control in the Clifford hierarchy

[Paper](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 library](PauliPeriod.lean) · [Statements and axiom audit](tests/audit.log) · [Kernel replay](tests/replay.log)

[Xu and Wang, Open Problems 1 and 2, §5](https://arxiv.org/pdf/2602.22201#page=19) ask how high coherent control can raise the level of a gate, and how the largest number of squarings needed to reach a Pauli grows with the number of target qubits. The [QIQCOP Zoo formulation of Problem 1](https://qiqc-op.com/problem/op_e432fc5ff73e63be/) specifies the four Pauli phases, the finite-level requirement on the controlled gate, and the question of a dimension-independent bound.

## Results

Write $\ell(U)$ for the least Clifford-hierarchy level of $U$, taking the value $\infty$ for gates outside the hierarchy. The first level is the Pauli group $\mathcal P_n$ with phases $\pm1,\pm i$. Put

$$
m(U)=\min\{t\ge0:U^{2^t}\in\mathcal P_n\},\qquad
m_*(U)=\min\{t\ge0:U^{2^t}\in U(1)\mathcal P_n\}.
$$

### Highest controlled level

Let $CU=\operatorname{diag}(I,U)$. For $n\ge1$, $k\ge2$ and $m\ge0$, let $L(n,k,m)$ be the largest **finite** $\ell(CU)$ among $n$-qubit $U$ with $\ell(U)\le k$ and $m(U)=m$.

* The Clifford result of [Xu and Wang, Theorem 3](https://arxiv.org/pdf/2602.22201#page=8) gives $L(n,2,m)=m+2$.
* For every $k\ge2$ one has $L(n,k,0)=2$ and $L(n,k,1)=k+1$. In fact $U^2\in\mathcal P_n$ forces $\ell(CU)=\ell(U)+1$ whenever $2\le\ell(U)<\infty$.
* For each fixed $k\ge3$ and $m\ge2$, **$L(n,k,m)\to\infty$ as $n\to\infty$**. This persists even when $\ell(U)=k$ is required exactly and both period conventions agree.
* [Section 21](output/pdf/paper.pdf#page=22) gives an explicit finite formula for $L$ in all dimensions. The formula can be evaluated by bounded enumeration and cyclotomic arithmetic. Its bound is very large. The asymptotic growth rate for fixed $k\ge3$, $m\ge2$ remains to be sharpened.

The examples in the following table are permutations of exact level three. In all three rows the controlled gate belongs to the hierarchy. Put $h=\lceil\log_2 b\rceil$.

| Family | Target qubits | $m=m_*$ | Lower bound on $\ell(CU)$ |
| --- | ---: | ---: | ---: |
| Counter, $b\ge3$ | $6b-4$ | $h+b$ | $h+b+2$ |
| Short selector, $r\ge0$ | $4\cdot2^r+5$ | 2 | $r+5$ |
| Long selector, $b\ge1$ | $24b-15$ | 3 | $h+b+5$ |

Adding a binary Jordan block to the last row gives any fixed $m\ge3$. Thus the lower bounds are logarithmic for $m=2$ and linear for fixed $m\ge3$. The selector construction exploits the repeated-commutator obstruction of [Anderson and Weippert](https://arxiv.org/abs/2410.04711). A Pauli on the target changes a fixed selector into one that alternates. The resulting gate can have a long period, while the two controlled gates differ by a Clifford.

### Largest periodicity

* The literal $m$ has no finite maximum for any $k\ge2$. The scalar $e^{2\pi i/2^{m+2}}I$ realizes $m$. The phase caveat was already noted in the QIQCOP record. Arbitrarily large literal exponents also occur at each exact input level $k\ge3$.
* For $M(n,k)$, the largest finite **projective** exponent $m_*$ among $U\in\mathcal C_k(n)$, [Section 22](output/pdf/paper.pdf#page=23) gives a finite formula. For every $n\ge1$, $k\ge3$,

$$
\frac{n+k}{8}\le M(n,k)\le n+k.
$$

In fact $U^{2^{n+k}}$ is scalar whenever $k\ge2$ and the projective exponent is finite. The proof uses a field automorphism acting by fifth powers on dyadic roots of unity and the separate orbits of two eigenvalues. The linear lower bound already holds at exact level three. The projective Clifford bound of [Xu and Wang, Theorem 4](https://arxiv.org/pdf/2602.22201#page=10) grows logarithmically in $n$.

### A finite membership test

Suppose $W$ acts on $N$ qubits, $D=2^N$, and each matrix entry satisfies a nonzero rational polynomial of degree at most $2^p$. If $W$ belongs to the hierarchy then

$$
\ell(W)\le H=1+(2^{p+N+2})^{D^5}.
$$

Thus testing level $H$ decides membership in the union for exactly specified algebraic inputs. For $W=CU$ with $U\in\mathcal C_k(n)$ and $U^{2^m}\in\mathcal P_n$ one may take $p=k-2+m$ directly. These are decidability results. The efficient algorithm sought in Open Problem 3 is outside their scope.

## Formal scope

The proofs use complex unitary matrices, tensor products of binary registers, and the full recursive hierarchy with the specified Pauli group. The top-level definitions $L$ and $M$ use bounded finite searches with classical equality tests. Their correctness over $\mathbb C$ is proved in Lean. Implementing exact algebraic number arithmetic, the optional graph optimization in §23, and the discussion of prior work are outside Lean.

| Paper | Formal development |
| --- | --- |
| §§1–3 | [Hierarchy](PauliPeriod/Stages.lean), [faithful Pauli representation](PauliPeriod/Representation.lean), [control](PauliPeriod/Blocks.lean), [projective convention](PauliPeriod/Projective.lean) |
| §§4–6 | [Block restriction](PauliPeriod/BlockTest.lean), [Pauli square](PauliPeriod/Square.lean), [sharpness](PauliPeriod/PeriodOne.lean), [literal periods](PauliPeriod/Sharp.lean), [Clifford endpoint](PauliPeriod/Clifford.lean) |
| §§7–10 | [Finite 2-group argument](PauliPeriod/Flags.lean), [product degrees](PauliPeriod/Product.lean), [wiring](PauliPeriod/Schedule.lean), [degree propagation](PauliPeriod/Drives.lean), [exact translation](PauliPeriod/Pairs.lean) |
| §§11–14 | [Selector](PauliPeriod/Switch.lean), [alternation](PauliPeriod/Alternate.lean), [short case](PauliPeriod/BeltDegree.lean), [three matrix witnesses](PauliPeriod/Constructions.lean), [arbitrary fixed periods](PauliPeriod/Idle.lean), [exact levels and unboundedness](PauliPeriod/Unbounded.lean) |
| §§15–17 | [Extension of automorphisms](PauliPeriod/Cyclotomic.lean), [field symmetry](PauliPeriod/Galois.lean), [eigenvalue ratios](PauliPeriod/Ratio.lean), [scalar bound](PauliPeriod/Upper.lean), [joint estimate](PauliPeriod/Asymptotic.lean) |
| §§18–20 | [Scalar removal](PauliPeriod/Stable.lean), [transfer tables](PauliPeriod/Tables.lean), [finite cutoff](PauliPeriod/Cutoff.lean), [algebraic entries](PauliPeriod/Algebraic.lean) |
| §21 | [Readout](PauliPeriod/Readout.lean), [finite enumeration](PauliPeriod/Search.lean), [maximum](PauliPeriod/Maximum.lean), [standard register](PauliPeriod/Bounds.lean) |
| §22 | [Reconstruction](PauliPeriod/Reconstruct.lean), [projective enumeration](PauliPeriod/Enumerate.lean), [maximum](PauliPeriod/Periods.lean), [standard register](PauliPeriod/Asymptotic.lean) |

## Verification

Run from this directory. The [toolchain](lean-toolchain) and [mathlib](lakefile.toml) are pinned to 4.19.0. There are no sibling dependencies.

~~~sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -I -S tests/check.py
sha256sum -c VERIFIED.sha256
~~~

[Audit.lean](tests/Audit.lean) traverses all 899 theorem entries across 71 project modules, including generated equation theorems and private declarations. The only axioms used were **propext**, **Classical.choice**, and **Quot.sound**. [Replay.lean](tests/Replay.lean) loads only the external imports and rechecks 1,087 project declarations in the pinned kernel.

The optional [integer check](tests/check.py) uses the Python standard library. It exhausts all inputs for the 14- and 20-qubit counters and some small selectors, then tests larger instances on selected inputs. This test supplies no hypotheses to Lean. See its [run log](tests/check.log). The [checksums](VERIFIED.sha256) cover the checked-in sources, logs and paper.

Automated contribution to solved-problems, awaiting independent mathematical review.
