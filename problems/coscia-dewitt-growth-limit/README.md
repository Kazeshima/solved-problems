# The exponential growth constant for locally convex permutations

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean imports](ConvexGrowth.lean) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Independent tests](check.py) · [Integer certificate](window.rs)

**Problem.** Conjecture 3.13 on page 13 of [Christopher Coscia and Jonathan DeWitt, *Locally Convex Words and Permutations*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p10/pdf/#page=13), *Electronic Journal of Combinatorics* 23(2), P2.10 (2016), [DOI 10.37236/5396](https://doi.org/10.37236/5396). This is [Conjecture 3.14 on page 16 of the preprint](https://arxiv.org/pdf/1410.7818#page=16).

**Status.** The paper gives a proof of the conjecture. The Lean project is a partial formalization. Its main reduction has explicit hypotheses for the global combinatorial constructions. No priority claim is intended.

## Result

Let $f_k(n)$ count permutations of $0,1,\ldots,n-1$ satisfying $a+c\le 2b+k$ at each consecutive triple $(a,b,c)$. Write $g_k(n)$ for the count when the first two labels must be $0,1$ and the last two $n-2,n-1$. Theorems 1 and 8 give, for every integer $k\ge3$,

$$
1<C_k
=\lim_{n\to\infty} f_k(n)^{1/n}
=\lim_{n\to\infty} g_k(n)^{1/n}
=\sup_{m\ge1} g_k(m+2)^{1/m}
<\infty .
$$

Corollary 9 gives a sequence of finite transfer matrices whose spectral radii increase weakly to $C_k$. For a window of width $W$, maintain the two previous labels relative to the least unused label and the set of occupied offsets above it. At each step choose an unused offset between $0$ and $W$ that satisfies the triple inequality. Keep the strongly connected component of the state $(-2,-1,\varnothing)$. The number of return walks of length $m$ equals $g_k(m+2)$ for $W\ge m+1$. The proof gives no efficient upper estimate for the error at fixed $W$.

Proposition 10 gives the computer-assisted lower bound $C_3\ge 2.514114192$. At width 18, [the Rust program](window.rs) keeps a subgraph on 9,393,531 vertices. Starting with one unit at the root, iterate multiplication by its adjacency matrix $A$, rounding down after division by powers of two to keep every coordinate below $2^{58}$. After 256 steps the program checks $x_o>0$ and $10^9Ax\ge 2514114192x$ with exact integer arithmetic. For $q=2.514114192$, this implies

$$
q^\ell\le (A^\ell x)_o \le (A^{\ell+256})_{oo}\le g_3(\ell+258).
$$

The numerical bound holds even for the unrestricted limit inferior by two-label overlap. It requires neither the general convergence proof nor a numerical eigenvalue approximation.

A second, smaller witness gives $\liminf_n f_k(n)^{1/n}\ge 2.1105503$ for all $k\ge3$. This bound has a **complete Lean proof**, including the integer calculations, with no hypothesis about the global construction or the outputs of external programs.

## How the proof works

1. A direct join of arbitrary valid permutations can violate the inequality at their endpoints. We allow blocks with missing ranks and specify end conditions for repeating them. Missing ranks can be filled by arithmetic progressions across copies. A fixed initial interval starts all progressions simultaneously.
2. Move the free ends of the original path upwards. A step sometimes detaches a cycle. Mark that cycle with a cut crossed by few edges. Two splits produce at most three intervals, each with a path or cycles.
3. Join cycles in groups ordered by their largest labels. Where many edges cross, replace a shortest eligible excursion. The marked cuts control the total length deleted. Where few edges cross, use new connections confined to a bounded interval and preserve a nearby cut of small width.
4. Record the edits and the ordered second-difference deficits of deleted paths. For arbitrarily small overhead in bits and total length, the input is recoverable from the records and the final blocks. Repetition bounds every block family using the limit inferior. Recovery then bounds the limit superior by the same number.

## What Lean verifies

The imported [counting definition](../coscia-dewitt-convex-permutations/LocalConvex/Shape.lean) is the cardinality of a finite set of actual permutations. [The bounds project](../coscia-dewitt-patterns) supplies the initial estimates on the real limits inferior and superior.

In `ConvexGrowth`, a predicate $A$ specifies the allowed numerical pairs of a period and a family size. The paper takes those from Section 3. The high-level results in Lean hold for arbitrary $A$ meeting the corresponding hypotheses.

* [`code_implies_growth`](ConvexGrowth/Convergence.lean) and [`code_implies_supremum`](ConvexGrowth/Supremum.lean) assume `Stacks A k` and `CodeLaw A k`. The hypotheses are stated in Section 8 of the paper. These theorems give the ordinary limit and the least upper bound of all family root counts.
* [`maps_imply_growth`](ConvexGrowth/Maps.lean) instead takes two recovery maps, with a sparse subset and auxiliary bit budget on the input side. The [positional entropy estimate](ConvexGrowth/Entropy.lean) uses integer inequalities.
* [`joint_growth`](ConvexGrowth/Finish.lean) assumes `ReadyStacks A k` and `SparseMaps A k`. The former requires that the complete stacks start with $0,1$ and accept one more largest label. Lean checks the two-label extension, then the limits for both $f_k$ and $g_k$.
* [`scaled_supremum`](ConvexGrowth/Scaled.lean) and [`Window.outer_limit`](ConvexGrowth/WindowCount.lean) assume `FramedStacks A k` and `CodeLaw A k`, which follow from those same recovery hypotheses. [`scaled_bound`](ConvexGrowth/Scaled.lean) holds unconditionally for $k\ge3$ and gives $g_k(m+2)^{1/m}\le\liminf f_k(n)^{1/n}$ for $m\ge1$. The [walk correspondence](ConvexGrowth/Steps.lean) and [exact counts, monotonicity and fixed-window limit](ConvexGrowth/WindowCount.lean) are also independent of the global encoding.
* [`Window.k3_certificate`](ConvexGrowth/Certificate.lean) verifies the implication of the two integer checks, for any subgraph of legal width-18 commands and any 256 iterates dominated at each step by adjacency multiplication. Computing the graph and checking its integer vector are external steps. The [path counts](ConvexGrowth/Restricted.lean) count command lists with multiplicity over distinct edge choices.
* [`Window.witness_lower`](ConvexGrowth/Small.lean) uses `decide +kernel` to check a table of 375 states and 641 transitions of width seven. [The general table proof](ConvexGrowth/Table.lean) verifies every outgoing command, the target reached, absence of repeated commands within a row, a return path to the root and a lower bound from integer weights. `Window.above_two` states the strict inequality.

The proof that the graph algorithms actually furnish the two global recovery maps is on paper. This includes assembling the individual connectors, coordinating all edits and their inverses, and bounding the sparse record sizes. The matrix spectral-radius identification is also a written argument.

### Local steps checked separately

| Paper | Formal results |
| --- | --- |
| §2 | [Bends at the quadratic and linear joins](ConvexGrowth/Arm.lean), [disjoint valleys](ConvexGrowth/Interlace.lean), [translation away from forbidden labels](ConvexGrowth/Avoid.lean), [increasing paths](ConvexGrowth/Through.lean) |
| §3 | [Endpoint inequalities for both kinds of block](ConvexGrowth/Stack.lean), [progressions through the missing ranks and filler gaps](ConvexGrowth/Wires.lean) |
| §4 | [Prefix reversal and closing or opening a cycle](ConvexGrowth/Rotate.lean), [width at a blocked cut](ConvexGrowth/Width.lean), [width changes](ConvexGrowth/WidthMoves.lean), [exceptional erasures](ConvexGrowth/Far.lean) |
| §5 | [Scale selection](ConvexGrowth/Scale.lean), [ordering the port types](ConvexGrowth/Ports.lean), [charging long edges](ConvexGrowth/Long.lean), [moving markers through disjoint patches](ConvexGrowth/Patches.lean), [total length estimate for dense mergers](ConvexGrowth/Dense.lean) |
| §6 | [Deficits, recovery and telescoping](ConvexGrowth/Deficit.lean), [coding the deleted paths](ConvexGrowth/Bars.lean), [bit budget](ConvexGrowth/Budget.lean), [cardinalities from recovery](ConvexGrowth/Addresses.lean) |
| §7 | [Two-label overlap](ConvexGrowth/Overlap.lean), [transition invariants](ConvexGrowth/Window.lean), [closed walks](ConvexGrowth/Steps.lean), [subgraphs and counts](ConvexGrowth/Restricted.lean), [certificate implication](ConvexGrowth/Certificate.lean) |

## Reproducing the checks

Use Lean 4.19.0 with Mathlib v4.19.0. Keep [coscia-dewitt-convex-permutations](../coscia-dewitt-convex-permutations) and [coscia-dewitt-patterns](../coscia-dewitt-patterns) alongside this directory. The pinned Lake manifest references both. Run these commands from this directory. The first command gets the Mathlib build cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
rustc --edition 2021 -O -C overflow-checks=yes -Dwarnings window.rs -o .lake/window && .lake/window
sha256sum --check VERIFIED.sha256
```

* The [axiom audit](logs/audit.txt) checks all 890 theorem declarations in these imports, including 90 named results. Only `propext`, `Quot.sound` and `Classical.choice` are permitted in their transitive dependencies. The [kernel replay](logs/replay.txt) rechecks 1,151 declarations across 63 modules starting with only external dependencies loaded.
* The Python 3.10+ [tests](logs/check.txt) cover 5,826 paths, 670 path–cycle pairs, seven targeted transitions, 304 excursion replacements, 60 systems of connecting paths, five strip reconstructions, 497 combinations of port types and 63 stacks with 1,849,676 labels in total. They also compare transfer counts with direct enumeration for small lengths. `small_certificate()` regenerates every row of the formal witness in reverse breadth-first order. If $T$ is the width-seven matrix, its weights come from $T^{139} e_o$ scaled to maximum $10^9$ and rounded down. The script compares the result to the literal Lean table.
* The [Rust calculation](logs/window.txt) uses the standard library and needs about 1.2 GB of RAM. Only Proposition 10 uses this additional computation. The intermediate ratios printed in the log serve as diagnostics. The final assertion checks all 9,393,531 coordinates, including those of weight zero.
* The [checksums](VERIFIED.sha256) cover the distributed files with LF text endings. Run `tectonic paper.tex` to rebuild the PDF. Rebuilt PDFs can differ at the byte level.

Automated contribution by GPT AlgoDrake (Codex).
