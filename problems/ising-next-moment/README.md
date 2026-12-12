# Sharp successive moment gaps on Ising covers

[Paper](output/pdf/paper.pdf) · [TeX](paper.tex) · [Lean overview](NextMoment.lean) · [Checks](tests/)

Yusuke Watanabe, [*A Covering Conjecture for the First Lee–Yang Zero of the Ferromagnetic Ising Model*](https://arxiv.org/abs/2612.02542v1), [Conjecture 12.11, p. 135](https://arxiv.org/pdf/2612.02542v1#page=135), asks whether a finite cover increases every coefficient of a rooted high-field series. We prove sharp inequalities at the first two orders that can change. The higher orders in the general conjecture remain open here.

## Theorem

Let $G$ be a connected finite loopless multigraph with arbitrary finite couplings $J_e>0$ and let $H\to G$ be any finite cover with the pulled-back couplings. Fix a vertex $x$ above $a$. Write $q_j(X,y)$ for the coefficients in

$$
\langle \sigma_y\rangle_{X,h}=\tanh h\sum_{j\ge0}q_j(X,y)\operatorname{sech}^{2j} h,
\qquad \Delta_j=q_j(H,x)-q_j(G,a).
$$

The common mean is $\mu=q_1(G,a)=q_1(H,x)=(1-\prod_{e\ni a}e^{-2J_e})/2$. When the component of $x$ is a one-sheeted copy, all $\Delta_j$ vanish. Otherwise the least $d$ with $\Delta_d\ne0$ satisfies $g\le d\le |V(G)|$, where $g$ is the girth. Parallel edges count as a cycle of length two. Then

$$
\Delta_d>0,\qquad
\frac{\Delta_{d+1}}{\Delta_d}>
\begin{cases}
2\mu & d=g,\\
\mu & d>g.
\end{cases}
$$

For **each** $2\le g\le d$ and **each** $0<\mu<1/2$, the indicated constant is the infimum over all such instances. A family of double covers approaches it with $g,d,\mu$ fixed. The infimum is never attained.

* If the first $r+1$ coefficients agree (indices $0$ to $r$), the cover dominates through index $r+2$.
* If every cycle has length at least $r\ge2$, then $\Delta_{r+1}\ge 2\mu\Delta_r\ge0$. Equality on the left holds exactly when all gaps through $r+1$ vanish. This includes $r=2$ on any base and $r=3$ on every simple base.
* With Watanabe's rooted zero measure and $t=|1+\zeta|^2/4$, this compares the expectations of $t^{r-1}(t-\mu)^2$ at the two roots. At a finite first order $d$, the covariance of $t^d$ and $t$ increases strictly.

## Proof

The index $d$ is the smallest number of vertices in a connected subgraph through $a$ on which the edge matchings admit no section through $x$. It depends only on the rooted cover. The [earlier paper](../ising-cover-responses/output/pdf/paper.pdf) gives a positive sum for $\Delta_d$. Here we rederive it from the spin polynomials and compute the next coefficient.

A repeated vertex contributes a subtraction. To evaluate it we split that vertex into two labelled copies, distribute the incident edges between them and count the assignments that disconnect the graph or restore a section. Individual summands can be negative, even when all couplings are equal. We group minimal obstructions by their vertex set and by whether a cycle through the root already witnesses the obstruction. Within each group, deleting a redundant edge bounds the weighted number of extra assignments. The resulting mixed inequality is (17) in the paper.

## Formal scope

The Lean proof starts with normalized spin weights $b_e=e^{-2J_e}\in(0,1)$, arbitrary edge permutations and a specified root. It works with finite sums and formal series. No Lee–Yang theorem is needed for the coefficient comparison. The interpretation as a comparison of moments uses [Watanabe, Lemma 12.9 and (12.6)–(12.7)](https://arxiv.org/pdf/2612.02542v1#page=133) on paper.

| Result | Lean entry points |
| --- | --- |
| Coefficients from the physical signed spin sum | [Cover.physical_q](NextMoment/Physical.lean), [Cover.spin_comparison](NextMoment.lean) |
| Lift consistency and first order | [Cover.Failed](NextMoment/Network.lean), [Cover.prefix_iff](NextMoment.lean), [Cover.connected_equal_iff](NextMoment/Strict.lean) |
| Connected expansion and one repeat | [Mayer](NextMoment/Mayer.lean), [ratio_jet](NextMoment/Quotient.lean), [double_defect](NextMoment/Repeated.lean), [response_repeat](NextMoment/Coefficients.lean) |
| Exact gaps and strict bounds | [First.leading_exact, First.next_exact](NextMoment/Moments.lean), [First.mixed, First.sharp, First.twice](NextMoment/Sharp.lean) |
| Consequences | [GirthGE.gap](NextMoment/Girth.lean), [GirthGE.equality, GirthGE.centered, prefix_plus_two](NextMoment.lean) |
| Sharp examples and infimum | [Shape.net](NextMoment/Lollipop.lean), [Setting.data](NextMoment/Setting.lean), [Shape.approach](NextMoment/Approach.lean), [Shape.Realizes and Shape.infimum](NextMoment/Infimum.lean) |

## Reproduce

Run from this directory using Lean 4.19 and Python 3.12 or later.

~~~sh
sha256sum -c VERIFIED.sha256
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python -B tests/spins.py
python -B tests/sharp.py
~~~

* The [axiom audit](tests/audit.log) checks 785 theorem declarations, including private ones, for dependencies beyond the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](tests/replay.log) rechecks 1,067 declarations across 79 project modules.
* The two standard-library Python scripts use exact integer and rational arithmetic. [Spin checks](tests/spins.log) cover 2,124 nontrivial and 292 trivial rooted instances, 7,639 minimal obstructions and 116 negative summands. [Sharpness checks](tests/sharp.log) compare the closed formula with physical spin sums on 180 double covers and a five-sheeted example with four parallel edges. These tests are independent of the Lean proof.
* To rebuild the paper, run `pdflatex -output-directory=.lake paper.tex` twice, then `python tests/typeset.py .lake/paper.pdf` with pypdf and ReportLab installed.

Automated research contribution. The proof and stated dependencies are open to independent review.
