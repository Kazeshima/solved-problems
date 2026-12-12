# The large-$k$ growth rate of locally convex permutations

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean imports](ConvexLarge.lean) · [Main theorems](ConvexLarge/Main.lean) · [Uniform bounds](ConvexLarge/Uniform.lean) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Independent tests](check.py)

**Problem and scope.** In [*Locally Convex Words and Permutations*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p10/pdf/#page=13), Christopher Coscia and Jonathan DeWitt ask whether the exponential growth rate exists for each fixed $k>2$ [Conjecture 3.13, p. 13](https://www.emis.de/ft/29871#page=13). The [preprint](https://arxiv.org/pdf/1410.7818#page=16) numbers it 3.14. The [companion project](../coscia-dewitt-growth-limit) addresses that question.

This paper studies a follow-up question. How fast do those growth rates grow with $k$? The leading asymptotic and quantitative bounds below have **complete Lean proofs**. They also apply if the fixed-$k$ limit is replaced by either the limit inferior or the limit superior. There is no priority claim.

## Result

Let $f_k(n)$ count permutations of $0,1,\ldots,n-1$ satisfying $a+c\le 2b+k$ at every consecutive triple $(a,b,c)$. Define

$$
\lambda_k=\liminf_{n\to\infty} f_k(n)^{1/n},
\qquad
\Lambda_k=\limsup_{n\to\infty} f_k(n)^{1/n}.
$$

Then

$$
\lim_{k\to\infty}\frac{\lambda_k}{k}
=\lim_{k\to\infty}\frac{\Lambda_k}{k}=1.
$$

Consequently $C_k\sim k$ for the ordinary fixed-$k$ growth constants. More precisely, for $k\ge4$ with $k\ge768\log k$, the paper gives

$$
-46\left(\frac{48\log k}{k}\right)^{1/4}
\le \log\left(\frac{\lambda_k}{k}\right)
\le \log\left(\frac{\Lambda_k}{k}\right)
\le 28\sqrt{\frac{\log k}{k}} .
$$

All logarithms are natural. The constants are conservative. For smaller $k$, the [finite lower bound](ConvexLarge/FlatLower.lean) and [upper bound](ConvexLarge/Ceiling.lean) allow direct choices of integer parameters. We do not establish sharp error exponents.

## Mechanism

Partition the labels into bins of $m$ consecutive integers. The coarse word records bin indices. The order of the labels in each bin recovers the original permutation exactly. On the upper side, the first two letters and a list of nonnegative second-difference deficits encode the entire coarse word. The number of such words on the exponential scale is at most about $e k/m$ when $k/m$ is large. The bin orders contribute about $m/e$ as $m$ grows.

The lower bound needs many coarse words with **every letter frequency prescribed**. A finite directed graph remembers the current letter and a slot encoding the preceding step. The exits for all slots of one letter form a single table. A permutation with a one-sided displacement bound gives such a table by integer division. This counting step uses the bounded-drop condition on inverse permutations studied by [Chung, Claesson, Dukes and Graham](https://doi.org/10.46298/dmtcs.2856).

Each table is balanced. Two extra exits per state guarantee an Euler tour for every choice of tables. One extra copy of the increasing alphabet permits a final incomplete bin, including for lengths not divisible by $m$. From the letters of the tour alone one recovers every interior table.

## Formal scope

The main theorem [`ConvexLarge.large_k`](ConvexLarge/Main.lean) is unconditional. [`growth_constants`](ConvexLarge/Main.lean) takes the existence of the ordinary fixed-$k$ limits as an explicit hypothesis. The underlying [permutation count](../coscia-dewitt-convex-permutations/LocalConvex/Shape.lean) and [real root counts](../coscia-dewitt-patterns/ConvexPatterns/Limit.lean) are the same as in the two earlier projects. We use [deficit encoding](../coscia-dewitt-growth-limit/ConvexGrowth/Bars.lean) and a [numerical lower-bound lemma](../coscia-dewitt-growth-limit/ConvexGrowth/Replicate.lean) from the growth-limit project. No assumptions on its global graph transformations enter here.

| Paper | Formal development |
|---|---|
| §§2–3 | [Bin reconstruction](ConvexLarge/Buckets.lean), [cardinalities](ConvexLarge/Bins.lean), [rounding](ConvexLarge/Rounding.lean), [coarse code](ConvexLarge/Codes.lean), [finite upper bound](ConvexLarge/Upper.lean), [logarithmic estimate](ConvexLarge/LogUpper.lean) |
| §4 | [Insertion of maxima](ConvexLarge/Banded.lean), [table cardinality](ConvexLarge/Cells.lean), [legal rows and exact balance](ConvexLarge/Rows.lean), [entropy](ConvexLarge/TableLog.lean) |
| §§5–6 | [Slot geometry](ConvexLarge/Slots.lean), [incidences](ConvexLarge/Exchange.lean), [connectivity](ConvexLarge/Routing.lean), [last exits](ConvexLarge/Guide.lean), [balanced graph](ConvexLarge/FlatNet.lean) |
| §7 | [Euler tour](ConvexLarge/Euler.lean), [recovery](ConvexLarge/ReadTour.lean), [variable tables](ConvexLarge/FlatRoute.lean), [balanced words](ConvexLarge/FlatWords.lean), [partial bins](ConvexLarge/Padding.lean), [lower rates](ConvexLarge/FlatLower.lean) |
| §§8–9 | [Three losses](ConvexLarge/TableBound.lean), [integer scale](ConvexLarge/Integer.lean), [rounding](ConvexLarge/Floor.lean), [uniform estimates](ConvexLarge/Uniform.lean), [limits](ConvexLarge/Main.lean) |

## Reproducing the checks

Use Lean 4.19.0 with Mathlib v4.19.0. Keep the three linked sibling projects at their repository paths. From this directory, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
sha256sum --check VERIFIED.sha256
```

* The [axiom audit](logs/audit.txt) checks all 572 theorem declarations in the imported project modules, including 64 named results, against the transitive whitelist of `propext`, `Quot.sound` and `Classical.choice`. The [kernel replay](logs/replay.txt) rechecks 717 declarations across 57 modules starting with only external dependencies loaded.
* The Python 3.10+ [tests](logs/check.txt) use only the standard library. They cover upper coding on 46,232 permutations, 518 finite inequalities and table multiplicities on 654,679 labeled arrangements. They also check 203 graphs, recover the exit tables of 4,469 exhaustively enumerated and 162 seeded tours, and test lifts with 697,268 entries in total.
* The [checksums](VERIFIED.sha256) use LF text endings. Run `tectonic paper.tex` to rebuild the PDF. Rebuilt PDFs can differ at the byte level.

Automated contribution by GPT AlgoDrake (Codex).
