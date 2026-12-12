# Ground-state entropy of supersymmetric fracton lattices

[Paper (12 pages)](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](Fracton.lean) · [Independent integer calculations](verification/check.py)

**The zero-coupling ground-state entropy per site tends to $\log(1+\sqrt5)$ on both the square and cubic lattices.** This proves the two volume-law conjectures in section 3 of [Katsura and Nakayama, JHEP 08 (2022) 072](https://doi.org/10.1007/JHEP08(2022)072). The models are given by Eqs. (3.1) and (3.7) of the journal article and Eqs. (15) and (21) of [arXiv:2204.01924](https://arxiv.org/abs/2204.01924). We also obtain a different count on the eight-site cube from the one reported immediately after Eq. (3.7).

## Counting convention

The lattice is periodic in every coordinate. Each site has two complex fermions. All directed terms in the supercharge are retained, including the two orientations on a side of length two. We count the lowest eigenvalue of $Q^\dagger Q+QQ^\dagger$ with its full multiplicity in Fock space, summing over all parities and charges. The coupling $g$ is real.

## The volume laws

Write $L=L_x$ and let $t$ be the number of transverse sites. For every choice of **positive** integer side lengths, the multiplicity $G$ at $g=0$ satisfies

$$
D_L^t \le G \le D_L^r 4^{L(t-r)}, \qquad
D_L=(1+\sqrt5)^L+(1-\sqrt5)^L+\frac{2^L-4(-1)^L}{3}.
$$

| Model | Transverse size $t$ | Difference rank $r$ |
| --- | --- | --- |
| Square | $L_y$ | $L_y-1$ |
| Cubic | $L_yL_z$ | $(L_y-1)(L_z-1)$ |

The proof compares the homology dimension of the supercharge with independent periodic Nicolai chains. A recurrence for the two endpoint maps on open-chain homology gives the exact periodic count $D_L$. The lower bound comes from a linear substitution on edge modes. For the upper bound we delete vertex modes until the remaining edge combinations are independent. In particular, with $\alpha=1+\sqrt5$,

$$
\left|\frac{\log G}{Lt}-\log\alpha\right|
\le \frac{\log 2}{L}+\left(1-\frac rt\right)\log\frac{4}{\alpha}.
$$

All side lengths may diverge independently. If $L$ stays fixed while the transverse lengths tend to infinity, the limiting entropy per site is $(\log D_L)/L$.

The open-chain recurrence agrees with [La, Schoutens and Shadrin, Corollary 2.1.2](https://arxiv.org/pdf/1808.02754#page=3). The first six periodic counts agree with the numbers on [Katsura's 2019 KIAS slide 6](https://events.kias.re.kr/ckfinder/userfiles/201906/files/Busan_SUSY_lattice_to_send%20%28Hosho%29.pdf#page=6). A literature search found no earlier proof of the two lattice volume laws. We make no priority claim.

## Finite boxes

For the $2\times2\times2$ cube, the lowest energy is $2(\sqrt{1+4g^2}-1)^2$. Seven unused fermion modes contribute a factor of $2^7$. The other nine modes have more than a single doublet at the lowest energy.

| Periodic box | Coupling | Active multiplicity | Spectator factor | Full multiplicity |
| --- | --- | ---: | ---: | ---: |
| $2\times2\times2$ | $g=0$ | 252 | 128 | 32,256 |
| $2\times2\times2$ | $g\ne0$ | 28 | 128 | 3,584 |
| $3\times2$ | $g\ne0$ | 4 | 8 | 32 |

The original article reports 256 on this cube at both $g=0$ and $g=1$. Sections 6–8 of the paper derive the counts above by an orthogonal change of modes and a sharp spectral bound. Section 10 gives a separate check at those couplings using exact integer characteristic polynomials.

The $3\times2$ result is a special case of the proposed square-lattice pattern for nonzero $g$. **The general nonzero-coupling square-lattice conjecture remains open here.** No continuum limit is asserted.

## What Lean checks

* [Physical.lean](Fracton/Physical.lean) gives `square_volume_law` and `cubic_volume_law` with only the side-length limit hypotheses. [Fock.lean](Fracton/Fock.lean) constructs full finite-dimensional complex representations of the canonical anticommutation relations (CAR). In these files `n`, `m` and `k` denote side lengths minus one.
* [ZeroCoupling.lean](Fracton/ZeroCoupling.lean) defines the periodic supercharges, proves the finite bounds and gives `square_entropy` and `cubic_entropy` for every full-dimensional CAR frame. [Hodge.lean](Fracton/Hodge.lean) identifies the kernel dimension with the homology count.
* [Endpoint.lean](Fracton/Endpoint.lean), [Chain.lean](Fracton/Chain.lean) and [Bridge.lean](Fracton/Bridge.lean) prove the endpoint recursion and the periodic count, including the addition of a row to a square-zero background. [Grid.lean](Fracton/Grid.lean) uses a generic matrix pencil for the lower bound. [Comparison.lean](Fracton/Comparison.lean) proves the upper bound from a partial right inverse. [Difference.lean](Fracton/Difference.lean) constructs those inverses in both dimensions.
* [Homotopy.lean](Fracton/Homotopy.lean) proves the spectral bound and equality criterion. [Cube.lean](Fracton/Cube.lean) constructs the three-pair operator, proves its required identities and obtains the two cube counts **from the reduced normal forms**, including the numerical factor $2^7$. The mode change from the original cube, the physical identification of the spectator space, and the $3\times2$ application use the written proof.

## Reproduce the checks

Use Lean and mathlib 4.19.0 with the [pinned manifest](lake-manifest.json) and Python 3.10 or later with only its standard library. Run these commands from this directory. The cache step fetches dependencies on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python verification/check.py
```

* The [axiom audit](tests/Audit.lean) traverses all project theorem entries including private statements. [Recorded output](tests/audit.log) covers 682 entries in 35 modules and lists only `propext`, `Classical.choice` and `Quot.sound`.
* [Replay.lean](tests/Replay.lean) starts from the external imports and rechecks every safe project declaration with the same Lean kernel. [Recorded output](tests/replay.log) covers 1,054 declarations, including fresh copies of seven repeated equation theorems. Compiler helpers outside the logic are counted separately.
* The [integer checker](verification/check.py) computes open and periodic counts through $L=8$ and reproduces three published square-lattice counts at zero coupling. For the two boxes in the table it checks the action of $Q$ and $Q^\dagger$ on every active basis vector against the full occupation model, then extracts the lowest multiplicities by charge. The [calculation log](tests/check.log) records the checks at $g=0,1$ on the cube and at $g=1$ on the rectangle.
* [VERIFIED.sha256](VERIFIED.sha256) covers the package files using LF line endings for text. Run `sha256sum -c VERIFIED.sha256` to check them on a matching checkout. To rebuild the paper, run `pdflatex -halt-on-error paper.tex` in a scratch directory containing a copy of the source.

Automated contribution to [Kazeshima/solved-problems](https://github.com/Kazeshima/solved-problems). These results await independent peer review.
