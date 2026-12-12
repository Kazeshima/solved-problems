# The state maximum on eight rows

**The unrestricted maximum is 35,764.** The next two distinct values are 35,763 and 35,752. The [paper](output/pdf/paper.pdf) ([LaTeX source](output/pdf/paper.tex)) proves these assertions by a combination of mathematics and exhaustive computation. It classifies and counts all markets at the eight largest distinct values.

## Problem and results

Take eight proposers and eight receivers, with strict complete preferences. Under proposer-oriented deferred acceptance, a scheduler chooses one free proposer to make its next offer at each step. For one fixed market, count the distinct reachable states of offer counters and held offers, including the initial and terminal states. Maximize over all markets. There is no primeness restriction.

Yoshiteru Ishida poses this question for arbitrary size in [§7, Question B](https://arxiv.org/pdf/2610.05617v1#page=26) of [*Prime factorisation of stable-matching instances: uniqueness, simultaneous products, and an exact census*](https://arxiv.org/abs/2610.05617v1), 4 October 2026. See also the [serial model](https://arxiv.org/pdf/2610.05617v1#page=3), [bounds near Proposition 21.4](https://arxiv.org/pdf/2610.05617v1#page=25) and [source code](https://github.com/i4dagh/smprime).

The [companion paper](../ishida-state-maximum/output/pdf/paper.pdf) gives the exact maximum through seven, an asymptotic estimate, and the maximum at eight under a common leading triple. This means that every proposer puts the same set of three receivers first in some order. The new result removes this hypothesis at eight. **The exact formula for general $n$ remains open.** The first eight values are

$$
2,\quad 5,\quad 15,\quad 52,\quad 232,\quad 1091,\quad 6037,\quad 35764.
$$

The first-choice partition lists the positive multiplicities of the receivers chosen first, in descending order. These are the six largest maxima conditioned on that partition. Every other partition has maximum strictly below 35,400.

| Partition | Maximum | Lean proof for an attaining market |
|---|---:|---|
| $4+4$ | 35,764 | [`example44`](EightRows/Evidence.lean#L54) |
| $5+3$ | 35,628 | [`example53`](EightRows/Examples.lean#L134) |
| $4+3+1$ | 35,614 | [`example431`](EightRows/Examples.lean#L254) |
| $3+3+2$ | 35,494 | [`example332`](EightRows/Examples.lean#L374) |
| $4+2+2$ | 35,464 | [`example422`](EightRows/Examples.lean#L494) |
| $5+2+1$ | 35,425 | [`example521`](EightRows/Examples.lean#L614) |

Any market with at least 35,600 states has a common leading triple. When all proposers run to the cap of three offers, the five free rows also agree on their fourth choice. The three highest counts have labelled frequencies $L,L,L/240$ respectively, where

$$
L=(8\cdot 7\cdot 6)\,8!\cdot 48\,(3!\,2!\,3!)\,(8!)^5\,(5!)^3\,\prod_{s=1}^5 s!.
$$

Corollary 7 gives the complete distribution above the second-largest common-triple optimum. Each table entry is exact. No other count above 35,746 occurs.

| States | 35,764 | 35,763 | 35,752 | 35,751 | 35,750 | 35,749 | 35,748 | 35,747 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Frequency in units of $L/240$ | 240 | 240 | 1 | 5 | 18 | 30 | 30 | 108 |

The proof of Theorem 6 shows why a one-state loss can occur and why a loss of two through eleven cannot. On an optimal leading triple, the first disagreement on the next choice among five, four, three or two remaining rows costs at least 187, 72, 12 or 1 states respectively. At two rows the loss is exactly one. A separate computation excludes intervening values of the optimum for a fixed triple.

Searches for the source identifier, title and terms for extremal reachable-state counts in serial deferred acceptance did not locate an earlier answer at eight. This search is limited. The number of stable matchings, the number of schedules and the number of offers are distinct statistics. This package is an automated research contribution by OpenAI Codex. It makes no claim of priority or peer review.

## How the computation is reduced

1. A history is determined by the offers made so far. The [companion grid theorem](../ishida-state-maximum/StateMaximum/Counting.lean#L151) counts states using the terminal ranks on subsets of proposers. Here we show that the occupied receivers and the set of proposers held are fixed throughout a capped grid.
2. On the high side, with at least four occupied receivers, expand each rank product twice. The first expansion clips the longest ranks and the second charges the excess above a baseline. Theorem 5 bounds a whole occupancy by a sum of symmetric, increasing functions of the terminal rank vectors of restrictions. A finite assignment problem bounds those vectors using only the visible beginnings of the preference lists.
3. On the low side, with at most three occupied receivers, a positive row has made at most three offers. Group by first receiver. For two represented groups, only one additional receiver can be visited in a given history. Merge colours, project onto the two initials and count possible extensions. Seventeen cases remain for a joint priority search.
4. The resulting upper bounds for every market without a common triple are at most 35,599 for $4+4$ and $5+3$, and 35,399 otherwise. The companion's [common-triple search](../ishida-state-maximum/eight.tsv) supplies the remaining case. Theorems 1 and 6, along with Corollary 7, use the companion's results, including the small exact maxima and the completion theorem. See its [reproduction instructions](../ishida-state-maximum/README.md#reproduction) to check those inputs.

## Lean coverage

Keep [ishida-state-maximum](../ishida-state-maximum/) and [ishida-stable-matching](../ishida-stable-matching/) as siblings of this directory. The [Lake package](lakefile.toml) depends directly on the former, which in turn supplies the pinned mathlib and serial matching model. Most general market results use the namespace `StableMatching.Market`. The example certificates use `EightRows` and `StateMaximum`.

| Paper | Kernel-checked results |
|---|---|
| §§1 and 15, lower bound and exact histogram | [`maximum8_lower`](EightRows.lean#L22), [`witness8_exact`](EightRows/Witness.lean#L109), [`witness8_histogram`](EightRows/Witness.lean#L114), [`upperLayer_bound`](EightRows/Witness.lean#L36), [`of_evidence`](EightRows/Evidence.lean#L33) |
| §3, capped grids | [`PrefixRun.occupied`](EightRows/Occupied.lean#L19), [`PrefixRun.holders_fixed`](EightRows/Missing.lean#L20), [`occupied_formula`](EightRows/Occupied.lean#L36) |
| §§4–5, clipping and second expansion | [`clipped_usable`](EightRows/RankClip.lean#L122), [`clipped_occupancy`](EightRows/RankClip.lean#L169), [`rank_expansion`](EightRows/RankExpansion.lean#L67), [`nat_mean`](EightRows/RankAM.lean#L10), [`rank_incidence`](EightRows/RankEnvelope.lean#L19), [`rank_envelope`](EightRows/RankEnvelope.lean#L84), [`rank_envelope_eight`](EightRows/RankEnvelope.lean#L132) |
| §6, feasible terminal assignments | [`slots_exist`](EightRows/Assignment.lean#L29), [`Slots.other_rank`](EightRows/Assignment.lean#L89), [`Slots.past_gap`](EightRows/Assignment.lean#L177), [`RankDominates.score`](EightRows/Dominance.lean#L78), [`Reads.cover`](EightRows/Words.lean#L96) |
| §6, numerical bound from words | [`Reads.envelope_bound`](EightRows/Objective.lean#L24), [`Reads.high_bound`](EightRows/Objective.lean#L39), [`eight_high`](EightRows/Layers.lean#L41), [`Words.Reads.total_bound`](EightRows/Layers.lean#L49) |
| §13, projection and lifts | [`Reach.project`](EightRows/Projection.lean#L20), [`recover_projection`](EightRows/Projection.lean#L83), [`Lift.optional_nonempty`](EightRows/Lifts.lean#L114), [`lifts_plain`](EightRows/Lifts.lean#L151), [`lifts_returning`](EightRows/Lifts.lean#L138), [`projection_bound`](EightRows/ProjectionBound.lean#L49) |
| §§16–17, stability | [`Initial.top_weight`](EightRows/Missing.lean#L49), [`Initial.missing_weight_full`](EightRows/Missing.lean#L125), [`crossing_min`](EightRows/Stability.lean#L21), [`weighted_hits`](EightRows/Stability.lean#L109), [`weighted_loss`](EightRows/WeightedLoss.lean#L33), [`Initial.disagreement_loss`](EightRows/WeightedLoss.lean#L91) |
| §§16–17, recursive transfer | [`transfer_sum`](EightRows/Peel.lean#L29), [`transfer_weights`](EightRows/Peel.lean#L80), [`coatom_weight`](EightRows/Peel.lean#L155) |
| §18, two further exact examples | [`exampleGapOne`](EightRows/GapExamples.lean#L134), [`exampleGapTwelve`](EightRows/GapExamples.lean#L254) |

The lower bound `35764 ≤ StateMaximum.maximum 8` is unconditional. The [form of the eight exact example statements](EightRows/Evidence.lean#L21) covers first-choice multiplicities, total counts and occupancy histograms. They use kernel reduction. The word bound starts from actual serial market states. The projection bounds have explicit hypotheses on the projected classes and eligible visitors. The weighted loss estimate takes small-market inequalities as inputs, and the transfer calculation assumes the first-winner decomposition.

**The finite exclusion, optimization over common triples and classification are outside the kernel proof.** In particular, the assignment algorithms, generation of cases, colour reductions, interpretation of possible holder pairs and exhaustive numerical searches are part of the mathematical and computational proof. Lean verifies estimates used in that proof. There is no Lean theorem asserting the complete upper bound of Theorem 1.

## Reproduce the results

Use an LF checkout and work in `problems/ishida-eight-rows`. The file manifest covers the supplied package, excluding itself and local build artifacts. Lean uses version 4.19.0. On a fresh checkout, install the pinned toolchain through elan before running the cache command.

```sh
sha256sum --check VERIFIED.sha256
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) checks every local theorem across all three projects, including private declarations, against the axiom list `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) checks the safe declarations again in the pinned kernel, starting with the external dependencies. The local audit checked 1,859 theorems, including 361 private declarations. Of the 1,859, 276 belong to this package. Kernel replay checked 2,504 declarations in 154 project modules, including six repeated equation theorems under fresh names.

The other verifiers use Python 3.10+ and Rust 2021 with standard libraries only. Tests used Python 3.14.0 and rustc 1.97.1. Use normal Python assertions and a 64-bit target. These commands are for a Unix-like shell. The temporary directory should be executable.

```sh
set -eu
work=$(mktemp -d)
for name in rank rerank scan serial peaks
do
  rustc --edition 2021 -O -Dwarnings -C overflow-checks=yes "$name.rs" -o "$work/$name"
done
```

### Verify all exclusions using the supplied tables

```sh
python3 -B verify.py "$work/rank" --cross "$work/rerank" > "$work/verify.txt"
cmp checks/verify.txt "$work/verify.txt"
{
  python3 -B examples.py
  python3 -B peaks.py
  python3 -B reference.py "$work/rank"
  python3 -B branches.py "$work/rank"
  python3 -B refinements.py "$work/rank"
} > "$work/reference.txt"
cmp checks/reference.txt "$work/reference.txt"
"$work/peaks" --serial > "$work/peaks.tsv"
cmp peaks.tsv "$work/peaks.tsv"
```

* [cases.py](cases.py) implements the finite reductions. [verify.py](verify.py) checks table domains, profile counts and all branch bounds. [rank.rs](rank.rs) uses a dynamic program retaining maximal sorted rank vectors. [rerank.rs](rerank.rs) enumerates assignments directly, uses another formula for the arithmetic mean estimate and evaluates the subset sum by explicit subsets. The two programs agree on **all five bounds for 1,060,303 queries**. The [transcript](checks/verify.txt) includes SHA-256 digests of the ordered queries and replies, a breakdown of the seventeen joint cases, and counts by stage of exclusion.
* For a smaller check, run `python3 -B verify.py "$work/rank"`, then [reference.py](reference.py). The resulting main transcript omits the independent enumeration line. The reference checks 1,234 assignment frontiers, exact rational estimates on 36 inputs, 20,227 small capped profiles and 258,620 of their grids, all seventeen joint witnesses and the unrestricted maximizer. Direct schedule enumeration uses no grid identity.
* [branches.py](branches.py) checks the colour multiset counts against a generating function and tests the one-group, cut and projection refinements by alternative enumerations. [refinements.py](refinements.py) checks the three- and four-initial low bounds, 1,293,686 named collapses and every four-name extension set. The 991,111 extensions before sharing repeated queries give 985,315 four-name queries.
* [examples.py](examples.py) directly checks all ten [common-triple examples](conditional.tsv) and reproduces the data of the five additional Lean certificates for the first-choice results. [peaks.py](peaks.py) checks the two further examples, all 27,648 deletions, the transfer counts, all 46,656 markets at size three and all eight labelled frequencies. Both scripts regenerate the corresponding Lean source in memory and compare it to the checked-in file. See the [combined results](checks/reference.txt).
* [peaks.rs](peaks.rs) reuses both companion evaluators for the 14,002,560 normalized $4+4$ profiles, checking every frequency in [peaks.tsv](peaks.tsv) independently. This file records the positive frequencies at scores at least 35,600. Running without `--serial` selects only the faster evaluator.

### Recompute the numerical tables

```sh
python3 -B recheck.py --scan "$work/scan" > "$work/tables.tsv"
cmp checks/tables.tsv "$work/tables.tsv"
python3 -B recheck.py --serial "$work/serial" --part joint
```

[scan.rs](scan.rs) uses bit-parallel closure, fixing row labels by initial priority. [serial.rs](serial.rs) uses rejection chains and inclusion–exclusion, fixing the order only within equal words. Both enumerate the same classes under different normalizations. They share the mathematical grid formula. The two full checks give identical values and profile counts for all **117,325 lines and 808,755,314 priority profiles**. The shorter sequence above uses the primary scan for the full check and repeats the seventeen joint cases serially. For a full independent run, replace the last command by

```sh
python3 -B recheck.py --serial "$work/serial" > "$work/serial.tsv"
cmp checks/tables.tsv "$work/serial.tsv"
```

The [recheck driver](recheck.py) can split the work with `--part small`, `--part pairs`, `--part triples`, `--part joint`, or one partition such as `--part 332`. Its [report](checks/tables.tsv) gives one SHA-256 digest and profile count per partition. With neither executable specified, the driver lists the supplied data without recomputing it.

| Input | Lines | Profiles | Format |
|---|---:|---:|---|
| [caps-small.tsv](caps-small.tsv) | 42,320 | 41,515,119 | Capped markets with 2–7 rows |
| [caps-pairs.tsv](caps-pairs.tsv) | 14,110 | 176,003,422 | Eight rows, two first choices |
| [caps-triples.tsv](caps-triples.tsv) | 60,878 | 560,910,373 | Eight rows, three first choices, no common triple |
| [joint.tsv](joint.tsv) | 17 | 30,326,400 | Eight rows, two first choices and several actual colours |

The seven fields of a cap line are the group sizes, the three five-digit type multiplicities of §7, the profile count, the maximum with all groups represented and the maximum with the additional third receiver occupied in a two-group case. The last field is zero for a three-group case. Joint lines give the eight capped words with one-based receiver labels, profile count and maximum mixed low count. [witness.tsv](witness.tsv) appends a strongest-first priority permutation for each receiver in one-based row labels. [conditional.tsv](conditional.tsv) instead uses the zero-based convention of §15 with increasing scores, the eight words on the leading triple, and three lists of receiver scores. The remaining list entries are receivers 3 through 7 in order, and those receivers prefer the larger labels.

To regenerate the joint requests from the cap tables alone, use the commands below. The first command stops after the requests, before checking the final exclusions. To regenerate a cap file, use `"$work/scan" caps small` or the corresponding family and redirect stdout. To typeset the paper, run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` twice in a scratch directory with the source file.

```sh
python3 -B verify.py "$work/rank" --requests "$work/requests.txt"
"$work/scan" joint < "$work/requests.txt" > "$work/joint.tsv"
cmp joint.tsv "$work/joint.tsv"
"$work/serial" joint joint.tsv > "$work/witness.tsv"
cmp witness.tsv "$work/witness.tsv"
```
