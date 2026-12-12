# The first Lee–Yang zero on covers of K₃,₄

[Paper](output/pdf/paper.pdf) · [TeX](paper.tex) · [Lean overview](StarCover.lean) · [Checks](tests/)

Yusuke Watanabe, [*A Covering Conjecture for the First Lee–Yang Zero of the Ferromagnetic Ising Model*](https://arxiv.org/abs/2612.02542v1), identifies $K_{3,4}$ as the exception left over in the seven-vertex triangle-free case. See [Conjecture 1](https://arxiv.org/pdf/2612.02542v1#page=2), [Proposition 7.23](https://arxiv.org/pdf/2612.02542v1#page=78) and [Remark 7.26](https://arxiv.org/pdf/2612.02542v1#page=79).

## Result

Let $G$ be a connected simple graph on seven vertices with a degree-three vertex $w$ whose neighbours are pairwise nonadjacent. Give the edges arbitrary finite positive couplings. Let $t_G$ denote the first positive zero in the common imaginary field. If $G$ has a cycle, then for every nontrivial finite cover $H\to G$ with the pulled-back couplings,

$$
t_H \le s_w(G,J,\mathbf 1) < t_G .
$$

Here $s_w$ is the comparison time of [Watanabe, Lemma 11.16](https://arxiv.org/pdf/2612.02542v1#page=123), computed on the base alone. A union of copies of $G$ has $t_H=t_G$. Trees have only trivial covers.

* This proves the conjecture for **every** $K_{3,4}$ with positive couplings and **any** sheet count. Combined with Watanabe's Theorem 7.24, it gives Conjecture 1 for every connected simple triangle-free graph on seven vertices.
* For example, on $K_{3,4}$ with $e^{2J}=2$ on all twelve edges, $\tan s_w$ lies between $0.3259$ and $0.3260$, while $\tan t_G$ lies between $0.331$ and $0.332$.
* Section 14 gives a nonuniform version. With $a$ the minimum direction at the neighbours of $w$ and $Y$ the sum of the directions away from $w$, it assumes $a,\lambda_w>0$, $Y\le6a$ and $Y+\lambda_w\le8a$. Arbitrary directions and the general covering conjecture are outside the claim.

## Proof idea

Set the entire fibre of $w$ to angle zero. Summing out the stars leaves a six-vertex graph with a triangle on the neighbours of $w$. Its cover has three marked spins at a chosen star. The magnetization of the deleted spin involves their cubic moment. Ordinary magnetization comparison on the remaining graph does not immediately control that moment.

Use three families of reduced-parameter tests. Each reduces an opposite edge and two angles and compares the magnetization at the remaining vertex. A positive combination cancels all pair moments, with coefficients chosen to control the cubic term. If one coefficient is too large, vary its weight while balancing the other two. Compactness and convex interpolation give the required crossing even when the equation for an angle reduction has several roots.

The phase bound $s_w\ge\pi/16$ puts the comparison time in the range of this argument. After averaging the rooted comparison, Watanabe's fibre restoration bound rules out a later first zero in the cover.

## Formal scope

The proof is accompanied by Lean 4.19 and Mathlib code. The external analytic and six-vertex results have precise hypotheses in the code. Their application to this model is justified in the paper.

| Layer | Statements and scope |
| --- | --- |
| Local inequality | [Balancing](StarCover/Balancing.lean) proves the scalar implication. It includes a [closed-set crossing](StarCover/Crossing.lean), [positive polynomial certificate](StarCover/Polynomial.lean) and [endpoint bound](StarCover/Endpoint.lean). |
| Spin identities | [Star elimination](StarCover/Factor.lean), [cubic coefficients](StarCover/Conversion.lean), [tilted responses](StarCover/Tilt.lean), [comparison of observables](StarCover/SpinComparison.lean) and [sign after restoration](StarCover/Uniform.lean). |
| Arbitrary covers | [K34.partition](StarCover/Model.lean) is the spin sum on a finite sheet type. Its three star matchings are identities after relabelling and nine further permutations are unrestricted. [The phase bounds](StarCover/Phases.lean) are proved from the spin model. |
| Ising inputs | [Region and NoInversion](StarCover/SixInputs.lean) specify positivity and monotonicity on the reduced models, and the rooted comparison on their genuine covers at zero angle on the marked fibre. See Watanabe's Lemmas 2.16, 2.19, 7.1 and Proposition 7.23(b). |
| First zeros | [K34.strict](StarCover/FirstZero.lean) assumes first-region entry after decreasing angles and the reduced inputs. [K34.explicit_bound](StarCover/Explicit.lean) assumes the reduced inputs and stated consequences of Lemma 11.16 and Proposition 11.15. [Gap](StarCover/Gap.lean) proves the angle lower bound and averaging step. |

The full written argument includes the general seven-vertex setting and the nonuniform extension. No theorem of the source paper is installed as an axiom.

## Reproduce

From this directory, with Lean, Lake and Python 3.12 or later available, run

~~~sh
sha256sum -c VERIFIED.sha256
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -B tests/spins.py
python -B tests/rays.py
~~~

* The [axiom audit](tests/audit.log) checks 311 theorems, including private declarations, and allows only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](tests/replay.log) rechecks 578 declarations in 34 project modules.
* [Spin sums](tests/spins.py) use integer polynomials and rational signs. They verify the worked example, 1,441 nontrivial cover and coupling pairs, nine literal double-cover spin sums and 5,775 individual response comparisons. [Angle and edge reductions](tests/rays.py) check 34,944 tests at 364 marked roots, including effective couplings in quadratic fields. Both scripts use only the standard library.
* For the paper, run `pdflatex -output-directory=.lake paper.tex` twice and then `python tests/typeset.py .lake/paper.pdf` with ReportLab and pypdf installed.

Automated research contribution. The proof and stated dependencies are open to independent review.
