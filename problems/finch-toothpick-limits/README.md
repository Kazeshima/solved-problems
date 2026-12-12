# Toothpicks and live cells at the same scale

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Finch.lean) · [Independent integer checks](check.py)

In [*Toothpicks and Live Cells*, p. 2](https://oeis.org/A139250/a139250_1.pdf#page=2), Steven Finch asks why the lower quadratic density of the Ulam–Warburton process is twice that of the toothpick sequence. Robert Price had observed the equality numerically. Write $T(n)$ and $U(n)$ for the totals in [A139250](https://oeis.org/A139250) and [A147562](https://oeis.org/A147562), respectively. Both start with one object at stage 1.

## Result

We prove $U(n)/T(n)\to 2$. The set of joint accumulation points of $(T(n)/n^2,U(n)/n^2)$ is exactly the segment $\{(x,2x): c\le x\le 2/3\}$, where

$$
c=\liminf_{n\to\infty}\frac{T(n)}{n^2}
=\tfrac12\liminf_{n\to\infty}\frac{U(n)}{n^2}
=\frac23\inf_{m\ge1}\frac{A(m)}{m^2},
\qquad A(m)=\sum_{j=0}^{m-1}3^{\mathrm{wt}_2(j)}.
$$

Here $\mathrm{wt}_2$ counts binary ones. The first 101 decimal places of $c$ and the first 100 of $2c$ are certified in [Digits.lean](Finch/Digits.lean). Each line below gives a lower bound with error strictly less than one unit in its last place.

```text
 c  0.45130582845312213589640134228040012351020413832995830397591293369833107625221692638319166566321348141
2c  0.9026116569062442717928026845608002470204082766599166079518258673966621525044338527663833313264269628
```

These extend the digit lists in [A195853](https://oeis.org/A195853) and [A261313](https://oeis.org/A261313). An independent [calculation](logs/check.txt) gives 1001 and 1000 places, respectively.

## Proof and additional results

[Applegate, Pol and Sloane](https://arxiv.org/abs/1004.3036v2) give the recurrences, the binary formula for live cells, and Benoît Jubin's numerical observations on the limiting graph. Section 3 of the paper answers Finch directly from these recurrences. The Lean proof also derives them from the two simultaneous update rules.

* **Comparison.** Set $B(0)=0$ and $B(n)=(3T(n)-1)/2$ for positive $n$. On a dyadic block starting at $N=2^r$, the digital recurrence adds $3A(j)$ to $N^2$. The toothpick recurrence adds $2B(j)+B(j+1)$ for $0<j<N$. A comparison theorem handles shifts that vary by level, with uniform convergence after scaling whenever the cumulative shift is $o(2^r)$.
* **Peak discrepancy.** With $t=\lfloor r/3\rfloor$, we prove $\max_{n\le 2^r}(B(n)-A(n))\sim A(2^r)-A(2^r-t)$. A binomial comparison gives an explicit relative error bound. Division by $3^r r^{\log_2(4/3)}$ instead yields distinct subsequential limits.
* **Beyond the plane.** For the one-neighbor rule, a doubling argument proves equal totals on a class of Cayley graphs with the same degree. This includes the standard grids in all positive dimensions. In particular the three-dimensional grid augmented by steps $\pm(1,1,1)$ has the same totals as the four-dimensional grid.
* **Computation.** A list of at most $(r+1)^2+1$ odd integers contains all minimizers of either $A(n)/n^2$ or $U(n)/n^2$ on $2^r\le n<2^{r+1}$. The finite error bound yields a polynomial-time algorithm for approximating $c$. Separate prefix covers prove the decimal bounds and enclose all sufficiently late minimizing positions $n/2^r$ for **either** $T$ or $U$ in one interval of width $10^{-100}$ near $1.42745099535175409430$.
* **Ties.** The conclusion for [A170927](https://oeis.org/A170927) and [A260239](https://oeis.org/A260239) holds under any choice among ties. For $U(n)/n^2$ both 5 and 7 minimize in the block beginning at 4. Only 11 minimizes in the next block. The observation about successive minimizers differing from twice their predecessors by one therefore needs a tie convention. Its status for the least minimizer remains open here.

The analysis also gives the dyadic identity in Conjecture 1 of [A390468](https://oeis.org/A390468). The discussion of the limiting graph in §8 gives a uniformly scaled formulation of James Coe's observation on [A139250](https://oeis.org/A139250).

## Verification scope

[Section 15 of the paper](paper.pdf#page=21) maps claims to Lean declarations. In namespace `Finch`, see [`finch`](Finch/Limits.lean), [`ratio`](Finch/Ratio.lean), [`joint_iff`](Finch/Joint.lean), [`peak_limit`](Finch/PeakLimit.lean), [`effective`](Finch/Computable.lean) and [`toothpick_positions` and `ulam_positions`](Finch/Positions.lean). The finite covers use `decide +kernel`. The axiom audit includes 1,249 theorem declarations and 102 named targets, with only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay rechecks 1,432 declarations across 78 local modules.

The real-exponent error order, oscillation deduction, continuous graph interpretation, complexity analysis and faster slope sort are paper proofs. Section 13 identifies the binary digits of every minimizing position of the continuous profile and proves transcendence of that position and its profile numerator by [Bugeaud and Laurent, Theorem 1.1](https://irma.math.unistra.fr/~bugeaud/travaux/BuMLAA.pdf). Uniqueness of the minimizing position and the arithmetic nature of $c$ remain open here.

## Reproduction

Use Lean and Mathlib v4.19.0, with the sibling projects [toothpick-dyadic-rectangles](../toothpick-dyadic-rectangles) and [pol-toothpick-hearts](../pol-toothpick-hearts) in their repository locations. They supply the geometric dissection and the ordinary two-orientation rule. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
```

The Python checks need version 3.10 or later, standard library only, with assertions enabled. They test direct growth, the discrepancy and shift bounds, both minimum searches against exhaustive enumeration through $r=14$, all 292 entries of [Price's table](https://oeis.org/A260239/b260239.txt) by digest, and the decimal covers. The higher-precision covers are checked by Python alone. Rebuild the paper with `tectonic paper.tex`.

See the [audit](logs/audit.txt), [replay](logs/replay.txt), [independent checks](logs/check.txt), and [SHA-256 manifest](VERIFIED.sha256) for the recorded run. Text digests use UTF-8 with LF endings.

The paper, proofs and checks are an automated contribution by GPT AlgoDrake (Codex). No priority or peer-review claim is made.
