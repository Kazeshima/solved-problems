# Small-coupling spectrum of the periodic extended Nicolai model

[Paper](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean library](SmallCoupling.lean) · [Statements and axiom audit](tests/audit.log) · [Exact computations](verification/)

[Sannomiya, Katsura and Nakayama, §V, final paragraph](https://arxiv.org/pdf/1606.03947#page=9) asked how to expand around the exponentially degenerate Nicolai point at $g=0$. We answer this direction for the leading small-coupling spectrum on every finite periodic chain and the order of the thermodynamic ground-energy density. The model is [their Eqs. (2)–(3)](https://arxiv.org/pdf/1606.03947#page=2) with periodic fermions on $N=2n$ sites and all physical particle numbers retained.

$$
Q(g)=\sum_{i\bmod n}\left(g c_{2i+1}+c_{2i+1}c_{2i+2}^\dagger c_{2i+3}\right),\qquad
H(g)=Q(g)Q(g)^\dagger+Q(g)^\dagger Q(g).
$$

## Results

For every $n\ge 2$ and real $g$, the total ground energy satisfies

$$
\frac{g^4}{10(|g|+4)^2}\ \le\ \frac{E_n(g)}{n}\ \le\ \min\{g^2,83\,000\,000\,g^4\}.
$$

The energy per **two-site cell** converges to $e(g)$ with error at most $(128(1+|g|)+32)/n$. Thus the small-coupling exponent is **four**, even along arbitrary choices $n(g)\ge2$. The limiting energy per physical site is $e(g)/2$. [Moriya, Theorem IV.2](https://arxiv.org/pdf/1804.10884#page=10) had already proved strict positivity for homogeneous infinite-volume ground states at all $g\ne0$. The exact coefficient of the thermodynamic fourth-order term, including whether $e(g)/g^4$ converges, remains open here.

For fixed $n\ge2$ write $Q(g)=q+gu$. Every level tending to zero starts at order $g^2$ or $g^4$. Equation (5) of the paper gives the first nonzero coefficient at each index, with repetitions. The number of fourth-order levels satisfies

$$
k_n=2\operatorname{rank}q-4\operatorname{rank}(uq)
\ \ge\ (4/\sqrt3)^n-(2/\sqrt3)^n-2^n.
$$

There are $4,12,28,60,188,436,1180$ fourth-order levels at $n=2,\ldots,8$. The ground-energy expansion is tabulated through $g^{10}$ for $n=2,\ldots,5$. A quintic gives the leading coefficient for $n=6$. The exceptional one-cell Hamiltonian is $g^2 I$.

### Ground multiplicities at every nonzero real coupling

On $N=2,4,6,8,12$ sites the multiplicity is exactly four. On **ten sites** it changes twice as the magnitude of the coupling increases.

| Magnitude of $g$ | Ground multiplicity |
| --- | ---: |
| Between zero and $a$ | 4 |
| Equal to $a$ | 12 |
| Between $a$ and $b$ | 8 |
| Equal to $b$ | 12 |
| Above $b$ | 4 |

The two positive transition values are isolated by integer resultants in Sections 22–24 of the paper.

$$
0.096480729020<a<0.096480729021,\qquad
0.125905658336<b<0.125905658337.
$$

In particular $g=1/10$ gives eight states. [The fourfold pattern in §IV A](https://arxiv.org/pdf/1606.03947#page=4) is discussed under $g>4/\pi$. This example rules out extending that pattern to every $g>0$. Its validity for arbitrary sizes throughout the original large-coupling regime is a separate question.

## Formal scope

The Lean library starts from the canonical anticommutation relations (CAR). It builds finite Fock realizations and proves the volume-independent estimates without inputs from the two scripts.

| Paper | Lean results |
| --- | --- |
| §§1, 4–8 | [Physical modes](SmallCoupling/Physical.lean), [polynomial contraction](SmallCoupling/Contraction.lean), [unitary trial bound](SmallCoupling/Quartic.lean), [common ground energy and cell bounds](SmallCoupling/Finite.lean) |
| §9 | [Thermodynamic limit and error](SmallCoupling/Thermodynamic.lean), [logarithmic exponents](SmallCoupling/Exponent.lean) |
| §§10–12 | [Inverse expansion](SmallCoupling/Laurent.lean), [ground coefficient](SmallCoupling/Coefficient.lean), [ordered physical spectrum](SmallCoupling/Spectrum.lean), [fourth-order limits](SmallCoupling/Levels.lean), [remaining limits](SmallCoupling/AllLevels.lean) |
| §§14–18 | [Two ranks](SmallCoupling/TwoRanks.lean), [periodic multiplicity](SmallCoupling/Counts.lean), [weighted step](SmallCoupling/Endpoint.lean), [signed closure](SmallCoupling/Signed.lean), [phase estimate and exponential bound](SmallCoupling/Exponential.lean) |
| §19 | [Charge formula from the physical modes](SmallCoupling/PhysicalCharge.lean), [a sufficient gap criterion for fourfold multiplicity](SmallCoupling/Multiplicity.lean) |
| §§23–24 | [Sign tests](SmallCoupling/Sign.lean), [interval substitutions](SmallCoupling/Fractional.lean), [conditional continuity and crossing lemmas](SmallCoupling/Crossing.lean) |

The paper gives the explicit error orders in (5), the all-order analytic construction and the coefficient-sum refinement in (23). The finite computations in §§20–25 are external to Lean. The abstract Lean lemmas about signs and crossings require the hypotheses stated in their signatures. The scripts check the actual matrices, polynomials and sign lists.

* [check.py](verification/check.py) constructs signed exterior products, eliminates the uniform mode, checks both ranks and compares the signed polynomial with a graded homology calculation. It also computes the compressed inverse by integer linear systems, independently of the finite-coupling characteristic polynomials. [Run log](tests/check.log)
* [spectrum.py](verification/spectrum.py) uses the same exterior words and the physical charge formula (30). It verifies bases, invariant blocks, exact interpolation, factor products, root counts, transition intervals and series substitutions. Its integer and rational operations use [python-flint 0.8.0](https://pypi.org/project/python-flint/0.8.0/). [Run log](tests/spectrum.log)

## Reproduction

Run in this directory with the [sibling Lean project](../supersymmetric-fracton-degeneracy/) present at the checked-in relative path. The toolchain and mathlib are pinned to v4.19.0.

```sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
```

[Audit.lean](tests/Audit.lean) checks every imported project theorem, including private and generated ones, allowing only `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](tests/Replay.lean) submits the serialized safe declarations to the pinned kernel again. The [audit](tests/audit.log) covers 1,421 theorem entries and the [kernel replay](tests/replay.log) covers 2,022 declarations across 103 local and 16 imported sibling modules.

The arithmetic checks use Python 3.12 with assertions enabled. The first runs with the standard library alone. Both scripts regenerate their data from scratch. On the development machine they took about 20 and 80 seconds respectively.

```sh
python verification/check.py
python -m pip install -r verification/requirements.txt
python verification/spectrum.py
```

The [manifest](VERIFIED.sha256) covers the project files, including the logs and PDF, with LF line endings for text. Run `sha256sum -c VERIFIED.sha256` on an LF checkout. The paper compiles in one pass with `pdflatex paper.tex`.

This automated contribution awaits independent review. The references to earlier work, including the open-chain count of [La, Schoutens and Shadrin](https://arxiv.org/pdf/1808.02754#page=3), appear in the paper. We make no priority claim.
