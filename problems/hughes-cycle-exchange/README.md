# Exact block exchange for shuffles along a cycle

[Research note (12-page PDF)](output/pdf/paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 proof](Cycle.lean) · [Independent check](check.py)

**Status.** This package answers two published questions for a class of word pairs of arbitrary lengths. The general questions remain open here.

* [Hughes, §11, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9) asks whether the minimum positive insertion degrees of all shuffles of two fixed words form an initial interval.
* [Ma, Zhang and Hughes, §10](https://arxiv.org/pdf/2610.39941#page=18) ask whether every output of degree $d>1$ admits some minimum mask with a whole block exchange giving degree exactly $d-1$.

## Results

A mask labels an output by the inserted source U and the base source V, with each source read in order. When U is nonempty, insertion degree is the minimum number of U-runs. An exchange interchanges an entire internal V-run with an adjacent U-run. The new mask has one fewer U-run. Its output could admit a still cheaper mask.

Take all adjacent letter pairs from both source words as arrows. Suppose equal tails are equivalent to equal heads for any two arrows. In other words, the arrows form a partial injection. The note calls this condition **reversible**. It includes two finite readings of the same cycle of distinct letters, with arbitrary lengths, period and starting phases.

1. For a reversible pair every output of degree greater than one has a minimum mask with an exact exchange. This implies no gaps.
2. At degrees two and three **every** minimum mask admits an exact exchange. The threshold is sharp by [Ma, Zhang and Hughes, Proposition 5](https://arxiv.org/pdf/2610.39941#page=7), whose bad degree-four mask already uses alternating binary sources.
3. For arbitrary sources it suffices for no gaps that every pair of contiguous nonempty factors with equal alphabets, equal first letters and equal last letters be reversible. In particular it suffices that deleting a set of letters private to their respective sources leaves a reversible pair. This extension concerns degrees. It does not assert an exact exchange.

The proof also works with either exterior tag on each side, counting changes of tag. For a reversible pair any output of minimum cost $r\ge 3$ admits an exchange from some minimum mask yielding minimum cost $r-2$. If $r\le 6$ one can use any minimum mask. A missing degree for arbitrary sources would imply failure of cost descent on a smaller or equal pair of matched factors with possibly different exterior tags. The reduced pair need not have an ordinary degree gap.

The central step temporarily relaxes the source lengths. Among paths saving at least two turns, pick a path with the closest source count. A single interval flip restores the count and gives a minimum mask from which an exact exchange can be certified. Section 10 gives a quadratic time and space construction. The complexity analysis and Python implementation are separate from the machine-checked proof.

## Scope and related work

The unary result in [Ma, Zhang and Hughes, Theorem 4](https://arxiv.org/pdf/2610.39941) already covers the one-letter cycle. Their Proposition 13 verifies bounded binary periodic families, including perturbations and specific extremal masks. Our theorem needs no length bound under the partial-injection condition. It makes no claim that a lexicographically first or last minimum mask always works.

The sibling study [hughes-shared-letters](../hughes-shared-letters) places local restrictions on common factors. A cycle can repeat a nonconstant common factor containing repeated letters as often as desired. Conversely the present proof requires the single-valued, injective successor rule for the exchange conclusion. A period with repeated letters such as `ABA` can violate that rule.

## Formal verification

Use Lean 4.19.0 and Python 3.10+ with assertions enabled. Keep the two sibling path dependencies [hughes-singleton-no-gap](../hughes-singleton-no-gap) and [hughes-singleton-insertion](../hughes-singleton-insertion) alongside this directory. They supply the slot-based insertion predicate, masks and their correspondence. No external Lean packages are required.

From this directory run

```sh
sha256sum -c VERIFIED.sha256
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python3 check.py
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of public and private theorem declarations from all three libraries. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. The reference run covers 1,793 theorems, including 849 in this library. [Replay.lean](Replay.lean) rechecks 2,158 serialized declarations in 88 project modules starting from the external environment, using the same pinned Lean kernel. It reports separately the compiler helpers outside the logic. See [audit](logs/audit.txt) and [replay](logs/replay.txt).

The declarations below use namespace `Hughes.Cycle`.

| Claim | Main declarations |
| --- | --- |
| Output constraints and count relaxation | [`Coherent.minimum_iff`, `Coherent.spacing`](Cycle/Period.lean), [`Near.augment`](Cycle/Augment.lean), [`Near.tight`](Cycle/Tight.lean) |
| Exact move after restoring the count | [`descent`](Cycle/Descent.lean), [`Reads.exchange`](Cycle/Block.lean), [`From.exchange`](Cycle/Degree.lean) |
| Criteria on a given minimum mask | [`Triple.exact`](Cycle/Direct.lean), [`Only.direct`, `three_active`, `direct_small`](Cycle/Few.lean) |
| Arbitrary cycles and the finite arrow condition | [`Wheel.exchange`, `Wheel.interval`](Cycle/Wheel.lean), [`Reversible.exchange`, `Reversible.interval`](Cycle/Small.lean), [`Reversible.direct`](Cycle/Given.lean) |
| Factor reduction and private letters | [`counterexample_factor`, `Hereditary.interval`](Cycle/Reduction.lean), [`private_interval`](Cycle/Erasures.lean) |

## Independent checks

[check.py](check.py) computes actual minima by grouping all masks by their emitted word. It tests the construction on all 130,980 eligible minimum masks among 244,320 masks with boundaries for periods 1 through 5, all relative offsets and positive source lengths of total at most 11. It separately checks the factor criterion on binary pairs of total length at most 8 and ternary pairs of total length at most 6, including empty words. These finite checks are independent of the Lean proof.

For the bad degree-four mask in Proposition 5 the program obtains the alternative minimum `VUVVUVVUUVVVU`. The exchange at cuts 2, 4 and 5 produces `0011010011010` of degree three. See the [complete reference output](logs/check.txt).

To regenerate the note, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice, then place the PDF under `output/pdf/`. The digest manifest records the distributed PDF and sources.

An automated assistant (OpenAI Codex) prepared the paper, formalization and check program. The questions, prior special cases and obstruction are credited to the authors above. No priority or peer review is claimed.
