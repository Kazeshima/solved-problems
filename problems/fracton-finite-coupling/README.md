# Finite-coupling multiplicities on supersymmetric fracton lattices

[Paper (22 pages)](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](FiniteCoupling.lean) · [Integer checks](verification)

**We prove the proposed ground-state count at sufficiently large finite coupling in every periodic rectangle, and at every nonzero real coupling on six strips.** The two sizes $2\times4$ and $2\times5$ are explicitly mentioned in [Katsura and Nakayama, JHEP 08 (2022) 072, p. 7](https://doi.org/10.1007/JHEP08(2022)072). **The conjecture for all sizes at every nonzero coupling remains open.**

## Model and results

Use the directed terms of Eq. (3.1) of the journal article, Eq. (15) of [arXiv:2204.01924](https://arxiv.org/abs/2204.01924), including both orientations on a side of length two. The fermions $c,d$ obey the canonical anticommutation relations. For the periodic box $X=L_x\ge2$, $Y=L_y\ge2$ and real $g\ne0$, set

$$
Q=\sum_{x,y}\left[g c_{x,y}-c_{x,y}c_{x+1,y}(d_{x,y}-d_{x,y+1})\right],
\qquad H=QQ^\dagger + Q^\dagger Q.
$$

We count the full dimension $G(g)$ of the lowest eigenspace of $H$, summing over all parities and charges. With $N=XY$ and $M=\max(X,Y)$, our sufficient condition is

$$
|g|>\frac{N^2}{2}+\frac{N^3 M^3}{4}
\quad\Longrightarrow\quad
G(g)=G_\ast(X,Y)=
\begin{cases}
4\cdot2^X & X>2,\\
2^{Y+3} & X=2.
\end{cases}
$$

The threshold grows with box size. The proof projects the interaction onto the lowest band of the free pairing operator. The resulting weighted occupation penalties have four minimizing configurations. A gap estimate isolates four states, and a conserved charge separates their supersymmetric doublets. Restoring the decoupled fermion modes contributes exactly $2^X$ when $X>2$ and $2^{Y+1}$ when $X=2$.

* At each fixed size any failure of the conjecture forces $G(g)>G_\ast(X,Y)$ at some **positive algebraic** $g$ at or below the threshold.
* Unless $X\equiv1\pmod4$ and $Y$ is odd, every energy level has multiplicity divisible by $G_\ast$.
* The following six counts hold throughout both open half-lines $g<0$ and $g>0$.

| $X\times Y$ | Full multiplicity | Proof in the paper |
| --- | ---: | --- |
| $2\times2$ | 32 | Interpolation of selected minors, §§13–14 |
| $2\times3$ | 64 | Interpolation of selected minors, §§13–14 |
| $2\times4$ | 128 | Positivity certificates and the threshold, §§12, 14–20 |
| $2\times5$ | 256 | Positivity certificates and the threshold, §§12, 14–20 |
| $4\times2$ | 64 | Positivity certificates and the threshold, §§12, 14–20 |
| $5\times2$ | 128 | Positivity certificates and the threshold, §§12, 14–20 |

The [companion paper](../supersymmetric-fracton-degeneracy/) gives the count 32 for $3\times2$ at every nonzero real $g$ and proves the volume laws at $g=0$. We found no prior proof of the results here in a targeted literature search. We make no priority claim.

## Formal scope

The Lean results use finite-dimensional complex Hilbert spaces. They are conditional on explicit operator data. The paper derives these data for the site model.

* [Lattice.lean](FiniteCoupling/Lattice.lean) proves `wide` and `two` with $X=n+1$, $Y=m+1$. The `Fourier` structure specifies the uniform term, local anticommutator rows, free band basis, residual occupation representation, momentum data and charge symmetries. [Spectators.lean](FiniteCoupling/Spectators.lean) transfers the active count through a supplied decomposition.
* [Momentum.lean](FiniteCoupling/Momentum.lean), [Contract.lean](FiniteCoupling/Contract.lean), [Rigidity.lean](FiniteCoupling/Rigidity.lean) and [Interaction.lean](FiniteCoupling/Interaction.lean) derive the projected interaction. [Weights.lean](FiniteCoupling/Weights.lean), [Local.lean](FiniteCoupling/Local.lean), [Bands.lean](FiniteCoupling/Bands.lean) and [Strong.lean](FiniteCoupling/Strong.lean) supply the estimates and the isolation argument. [Quartet.lean](FiniteCoupling/Quartet.lean) proves the multiplicity from the charge and symmetry hypotheses.
* [Acyclic.lean](FiniteCoupling/Acyclic.lean), [Exchange.lean](FiniteCoupling/Exchange.lean) and [Kramers.lean](FiniteCoupling/Kramers.lean) check the contraction, exchange and determinant arguments given their operator identities. The continuity and algebraicity argument of §11 is written.
* [Range.lean](FiniteCoupling/Range.lean) proves `finite_width` and `finite_height` for longer side four or five. In addition to the general hypotheses these take symmetry and grading data and a variational certificate on $0<|g|\le40000$. [Index.lean](FiniteCoupling/Index.lean) and [Rotated.lean](FiniteCoupling/Rotated.lean) specify the trial bound and positivity restriction. Lean also checks the small trial polynomials, convex interpolation, the Bernstein positivity rule, positive congruence and one-sided rounding. The block construction and the individual integer calculations are external to Lean. The two smallest strips use the written proof and [tiny.py](verification/tiny.py).

## Reproduce the checks

Use Lean and mathlib 4.19.0 with the [pinned manifest](lake-manifest.json) and a fresh CPython 3.12 environment. These commands start in this directory.

```sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -m pip install --only-binary=:all: -r verification/requirements.txt
python verification/projection.py
python verification/tiny.py
python verification/strips.py
python verification/rotated.py
```

* The [axiom audit](tests/Audit.lean) covers all 502 theorem entries including private statements across 40 modules. The [audit log](tests/audit.log) lists only `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](tests/Replay.lean) starts from the external imports and rechecks every safe project declaration with the same Lean kernel. The [replay log](tests/replay.log) covers 846 declarations including fresh copies of two repeated equation theorems.
* [projection.py](verification/projection.py) checks the Fourier and projected formulas in nine small boxes over exact roots of unity. This is an independent diagnostic. See the [projection log](tests/projection.log).
* [tiny.py](verification/tiny.py) proves the two smallest cases using integer interpolation and exact polynomial signs. See the [tiny log](tests/tiny.log).
* [strips.py](verification/strips.py) and [rotated.py](verification/rotated.py) regenerate the four larger cases from the occupation operators. The [reduction](verification/reduction.py) checks dimensions and symmetries. The [positivity checks](verification/positive.py) use approximate linear algebra only to propose integer witnesses. Every accepted inequality and every cancellation is checked exactly. The [width-two](tests/strips.log) and [height-two](tests/rotated.log) logs record the block sizes and test counts. Logs are never read as inputs.
* On the development machine the Python steps after installation took about 5, 11, 70 and 352 seconds, respectively. Peak resident memory was about 510 MiB for the largest check. For CI allow around 25 minutes and 1.5 GiB for these Python steps, in addition to the Lean build.
* [VERIFIED.sha256](VERIFIED.sha256) covers the package files using LF line endings for text. Run `sha256sum -c VERIFIED.sha256` to check them on a matching checkout. To rebuild the PDF, run `pdflatex -halt-on-error paper.tex` in a scratch directory containing a copy of the source.

Automated contribution to [Kazeshima/solved-problems](https://github.com/Kazeshima/solved-problems). These results await independent peer review.
