# Exact descent for insertion with repeated common factors

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean entry point](Shared.lean) · [Independent checks](check.py)

**Partial answer to an open problem.** C. E. Hughes asks in [§11, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9) whether the minimum positive insertion degrees of all shuffles of two fixed words form an initial interval. H. Ma, W. Zhang and C. E. Hughes ask in [§10](https://arxiv.org/pdf/2610.39941#page=18) whether every word of degree greater than one has some minimum assignment allowing a full block exchange of degree exactly one less. This package proves both conclusions for the class below. The unrestricted questions remain open here.

## Hypothesis

A factor is a contiguous subword. Under **(P)**, every factor shared by both words that contains at least two different letters satisfies both conditions.

1. Its letters are pairwise distinct.
2. At every occurrence in either word, each existing immediate neighbour lies outside the factor's alphabet.

Shared one-letter runs of arbitrary length impose no condition of their own. Examples include all pairs of repetition-free words, pairs without a common unequal adjacent pair and the repeated words `(ABCX)^m`, `(ABCY)^n` for all positive exponents and five different letters. In the last example the common factor `ABC` can occur arbitrarily often in both words. In contrast, if both words use a common binary alphabet and either length exceeds two, (P) rules out a shared unequal adjacent pair.

## Results

Tag inserted letters `U` and base letters `V`. A mask preserves both source orders. Its **displayed cost** is the number of maximal `U`-runs. The **degree** of the output word minimizes that cost over all masks for the word, with minimum positive slot count one for an empty inserted source.

* **Exact descent.** From every minimum mask of degree greater than one, some full exchange moving an inserted block right is exact. Some full exchange moving an inserted block left is exact as well. A full exchange swaps a whole separating `V`-run with one of its two neighbouring `U`-runs. Exactness means the resulting mask remains minimum and the degree falls by one. This proves singleton no-gap under (P).
* **Adjacent moves.** Exchanging adjacent opposite tags changes the degree by at most two. If a move drops two levels, swapping a pair of adjacent, oppositely tagged blocks in the same direction from the higher mask attains the intermediate degree. Their location may differ and they need not be maximal.
* **Ideals and filters.** Write $N\preceq M$ when $N$ can be reached from $M$ by steps `VU → UV`. For **any** mask, each smaller positive degree occurs both below it and above it. Every nonempty downset and every nonempty upset has an initial interval of degrees. The minimization for each emitted word is always global, even when the displayed masks are restricted to a downset or upset.

The word order fixes the direction labels. A rightward move of `U` is the exchange called $sL$ in [Ma, Zhang and Hughes, §3](https://arxiv.org/pdf/2610.39941#page=4). The labels used in this package follow the motion of the inserted block.

### A shortest two-level jump

For inserted word `ABC` and base word `BCF` the last two letters of the first mask can be transposed to give the second. Moving the fourth letter across the preceding two gives the third.

| Mask | Word | Displayed cost | Degree |
| --- | --- | ---: | ---: |
| `UVVUVU` | `ABCBFC` | 3 | 3 |
| `UVVUUV` | `ABCBCF` | 2 | 1 |
| `UUVVVU` | `ABBCFC` | 2 | 2 |

This shows why the choice of full exchange matters. The impossibility of an adjacent jump by two in total length at most five holds over every alphabet without (P).

## Formalization

The namespace is `Hughes.Gap.Shared`. A true tag denotes `U`. [The local predicate](Shared/Local.lean) is `Protected u v`. The abbreviation in mask form is `Neat m`. The stronger `Clean u v` asks for global uniqueness of the endpoints of every common unequal adjacent pair. [`Clean.protected`](Shared/Unique.lean) proves its sufficiency. The formal alphabet is arbitrary and needs no decidable equality assumption.

| Step | Declarations |
| --- | --- |
| Split equivalent representations | [`split_step`](Shared/Split.lean), [`barrier`](Shared/Barrier.lean), [`pin`](Shared/Pin.lean) |
| Find and propagate a strict improvement | [`saving_of_nonoptimal`](Shared/Best.lean), [`marked_swap`](Shared/Exchange.lean), [`terminal_swap`](Shared/ArcSwap.lean), [`advance`](Shared/Descent.lean) |
| Full block descent and Hughes's slot definition | [`right_descent`, `left_descent`](Shared/Descent.lean), [`degree_exact`](Shared/Minimum.lean), [`exact_shifts`, `Protected.interval`, `nodup_interval`](Shared/Spectrum.lean) |
| Adjacent jumps | [`adjacent_bridge`](Shared/Adjacent.lean), [`adjacent_interpolate`](Shared/Order.lean) |
| Ideal and filter spectra | [`realize_left`, `realize_right`, `ideal_interval`, `filter_interval`](Shared/Ideals.lean) |
| Sharp example and shortest length | [`Example.sharp`, `Example.sharp_adjacent`](Shared/Sharp.lean), [`short_adjacent`](Shared/Short.lean) |

The diagonal recognition algorithm in §3 of the paper and the general examples of repeated factors are explained in ordinary mathematics. The Python program additionally tests recognition by direct factor comparison. These checks are independent of the Lean proof.

## Reproduction

Run in this directory with Lean 4.19.0 and Python 3.10 or later. Keep the two sibling packages [hughes-singleton-insertion](../hughes-singleton-insertion) and [hughes-singleton-no-gap](../hughes-singleton-no-gap) at their relative paths. They supply the slot and mask definitions and basic lemmas. There is no Mathlib dependency.

```sh
sha256sum -c VERIFIED.sha256
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
```

* [Audit](Audit.lean) scans all imported theorem declarations in these three projects, including private ones. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as transitive axioms. The [reference log](logs/audit.txt) records 1,413 theorem declarations, including 144 private and 469 in this package.
* [Replay](Replay.lean) rechecks the serialized safe declarations in a fresh Lean environment with the pinned kernel. The [reference run](logs/replay.txt) rechecked 1,684 declarations in 88 project modules, counting local dependencies. The excluded 181 compiler helpers do not participate in the logical proofs.
* [The independent program](check.py) enumerates restricted growth strings for the equality patterns of $uv$, tries each source split, then enumerates all masks by position subsets. It groups by untagged output before checking exchanges and computes each principal ideal and filter by union of degree sets. The [reference output](logs/check.txt) covers 42,140 qualifying ordered pairs and 991,501 masks through total length eight, plus three longer repetitive examples. The count of jumps counts each unordered adjacent edge with degree difference two once.
* The manuscript builds with `pdflatex -no-shell-escape -halt-on-error paper.tex` in a scratch directory. The checked-in PDF was prepared using MiKTeX with shell escape disabled.

This is an automated research contribution. The original questions and the block-exchange framework are credited above and in the paper. No peer review or priority claim is implied.
