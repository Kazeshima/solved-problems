# Rooted Ising responses on graph covers

[Read the paper](output/pdf/paper.pdf) · [TeX source](paper.tex) · [Lean entry point](Ising.lean) · [Formal statements and axiom audit](tests/audit.log)

This note studies [Yusuke Watanabe, *A Covering Conjecture for the First Lee–Yang Zero of the Ferromagnetic Ising Model*, §12](https://arxiv.org/pdf/2612.02542v1#page=128). The starting point is [his identity for a double cover](https://arxiv.org/pdf/2612.02542v1#page=31). Watanabe already proved strict comparison of the first zeros for connected double covers and towers. Here the questions concern coefficients, roots at specified vertices, and higher zeros.

Let $H$ be a cover of a finite ferromagnetic multigraph $G$. Give each matching the coupling of its base edge. For a double cover, assign sign $-1$ to a crossed matching and $+1$ to a parallel one. A cycle is negative if its signs multiply to $-1$. Changing the names of the two sheets preserves this condition.

## Results

| Public question | Conclusion |
| --- | --- |
| [§12.3, the quotient comparison LT′](https://arxiv.org/pdf/2612.02542v1#page=136) | Every double cover, and every tower of them, satisfies $P_G(w)^m/P_H(w)-1\succeq 0$ coefficientwise. No cycle restriction is needed. |
| [Conjecture 12.11, individual coefficients](https://arxiv.org/pdf/2612.02542v1#page=135) | If deleting $a$ leaves no two vertex-disjoint negative cycles, $q_k(H,x)\ge q_k(G,a)$ at both lifts $x$ of $a$ for every $k$. This covers all roots of every double cover of a simple graph on at most six vertices. |
| [Conjecture 12.5 and Remark 12.7](https://arxiv.org/pdf/2612.02542v1#page=132) | The same deletion condition implies the rooted cumulant comparison, including arbitrary repetitions. The written proof uses [Camia, Jiang and Newman's corrected monotonicity theorem](https://arxiv.org/abs/2611.09151v1). |
| [Conjecture 12.1, pinned phase](https://arxiv.org/pdf/2612.02542v1#page=128) | Under that condition, if $H$ is connected, $\psi_{H,x}(t_G)\ge\pi$. Equality holds precisely when the cover is trivial off $a$. |
| [Problem 12.14, all zeros](https://arxiv.org/pdf/2612.02542v1#page=137) | If no two negative cycles in the **whole** base are vertex-disjoint, a connected double cover has exactly $2j-1$ positive zeros below the $j$th positive base zero, which it does not share. The count inequality also holds for arbitrary numbers of sheets when the cover is trivial off one vertex. |

If all the matchings except one can be made parallel, the rooted coefficient and repeated-mark comparisons hold for **any number of sheets**. For a connected cycle of $m$ sheets the counts strictly below and up to the $j$th base zero are $m(j-1)+\lfloor m/2\rfloor$ and $m(j-1)+\lceil m/2\rceil$. Section 8 also treats arbitrary permutations on doubled pendant edges.

For an unrestricted finite cover, [The first-discrepancy theorem](output/pdf/paper.pdf#page=12) identifies the first unequal rooted moment. It occurs at the minimum number of vertices of a connected edge set through $a$ on which a consistent choice of one lift per vertex starting at $x$ is impossible. The coefficient difference there is an explicit positive sum. If no such set exists, every coefficient agrees. The unrestricted claims at all later orders and the full covering conjecture remain open here.

## Formal verification

Use Lean 4.19.0 and the pinned Mathlib dependency. The model uses real formal power series in $w=\operatorname{sech}^2 h$. Its `Data.Z` is the paper's normalized $P$. The allowed edge parameters $b=e^{-2J}$ include both endpoints of $[0,1]$.

| Lean source | Scope |
| --- | --- |
| [Model](Ising/Model.lean), [Bounds](Ising/Bounds.lean), [Couplings](Ising/Couplings.lean) | Theorems `q_mono`, `q_couplings`, `q_nonneg` and `ratio_nonneg` for one graph. The proof uses the finite two-replica expansion in [Edges](Ising/Edges.lean). |
| [Decomposition](Ising/Decomposition.lean), [Ratio](Ising/Ratio.lean), [Tower](Ising/Tower.lean) | The finite signed-lift decomposition, `Data.LT'_difference` and `Tower.LT'`. The last theorem composes steps with matching intermediate partition series. |
| [Pin](Ising/Pin.lean), [Local](Ising/Local.lean), [Root](Ising/Root.lean) | The exact rooted identity, the regrouped lower bound and `Data.LT_local`. The hypothesis says that of two vertex-disjoint edge sets avoiding the root, one admits a switching to the all-positive signing. |
| [Normalized](Ising/Normalized.lean), [Transfer](Ising/Transfer.lean) | Under the global intersection condition, `loss_good` and `scaled_response` prove (10). Theorem `transfer_term` proves positivity of each high-field series term in (18). |

Sections 5–9 use written mathematical proofs, including the zero-field and phase arguments, the matrix identity for an arbitrary cycle, and the general first-discrepancy formula. The equivalence of switching and cycle balance is explained on page 2. None of these analytic results is assumed as an axiom in the formal development.

## Reproduction

Run in this directory. The four exact tests need only Python 3's standard library.

```sh
sha256sum -c VERIFIED.sha256
python tests/spins.py
python tests/defects.py
python tests/cumulants.py
python tests/zeros.py
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
```

- [Direct spin sums](tests/spins.py) check 848 covers and 7,584 roots through degree 12, including the first discrepancy and cases outside the proved classes. [Defect expansion](tests/defects.py) verifies 200 polynomial identities over the rationals.
- [Cumulants](tests/cumulants.py) checks 1,648 inequalities using a recursion on set partitions. [Zero counts](tests/zeros.py) uses Sturm sequences and polynomial gcds to distinguish strict and inclusive counting.
- [Audit](tests/Audit.lean) traverses all 340 theorem declarations in this project, including private lemmas, and permits only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](tests/replay.log) rechecked 476 declarations across 23 modules, starting from the external dependencies. [Replay.lean](tests/Replay.lean) skips compiler-generated execution helpers.

To typeset the note, run pdfLaTeX twice on [paper.tex](paper.tex), then run `python tests/typeset.py paper.pdf` with `pypdf` and `reportlab` installed. This adds navigation and the running heads.

Prepared with OpenAI Codex (GPT AlgoDrake) for the Solved problems project. No claim of priority or independent peer review is intended.
