# Extremal state counts in deferred acceptance

**Partial answer to Yoshiteru Ishida’s Question B, with a matching asymptotic estimate.** The exact counts at five, six and seven rows and the full equality cases at those sizes are given in the [paper](output/pdf/paper.pdf) ([LaTeX source](output/pdf/paper.tex)). The general exact maximum remains open.

## Question and results

In a balanced market with strict complete lists, let a free proposer take one step at a time. Vary the scheduler, keep the market fixed, and count distinct reachable pairs of proposal counters and held offers. The initial and final states count. Maximize this number over **all** markets of size $n$. There is no primeness restriction.

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $M(n)$ | 2 | 5 | 15 | 52 | 232 | 1,091 | 6,037 | 35,764 to 46,170 |

* Theorem 1 proves the exact entries. The bounds for eight rows are in §§15 and 26. Theorem 10 proves **35,764** is exact among eight-row markets in which all proposers put the same three receivers first in any order. It also classifies that family’s maximizers.
* Theorem 2 gives the leading logarithmic correction to $V_n$, the number of idempotent maps on $n$ labelled elements. Equivalently, $V_n$ counts partitions with a distinguished member in every block.

$$
V_n=\sum_{h=1}^n\binom nh h^{n-h},
\qquad M(n)=V_n\,n^{-\log_2\log n+O(1)}.
$$

Lean proves this asymptotic for the maximum over all strict complete markets. For $n\ge 2^{2^{24}}$ the error in the exponent lies between $-20{,}000{,}080{,}016$ and $269$. These constants are chosen for ease of verification. The ratio $M(n)/V_n$ is smaller than every inverse polynomial. At the same time $\log(M(n)/B_{n+1})\sim n\log\log n/\log n$ for Bell numbers $B_j$. The upper proof records how larger proposer restrictions can force many extra proposals, then bounds how many smaller restrictions each record can represent. The lower proof uses a random market in which each rejection increments the smaller of two ranks.

* Theorem 3 partitions reachable states into rectangular grids. For an unrestricted market $I$, let $q_p(S)$ be the number of offers made by proposer $p$ when just the rows in $S$ can propose, run to completion. The state count is

$$
N(I)=\sum_{H\subseteq P}\prod_{p\notin H}q_p(H\cup\{p\}).
$$

This yields an exact algorithm using $O(n^2 2^n)$ arithmetic operations. A capped version handles prescribed prefixes, support restrictions and represented groups.

* Theorems 4 and 9 analyze completion after a fixed common leading block of $d$ receivers. For $5\le k=n-d\le8$, identical tails always optimize the count exactly when $d\ge k-3$. Below this threshold some prefixes admit strictly better tails. For every $k$, $5(k-2)\le3d$ is sufficient.
* Lemma 8 gives sharp simultaneous bounds on every factorial moment of the number of outside rows of maximum grid width. They yield $M(8)\le57{,}445$ directly. A deletion argument improves this to 46,170 using the size-seven result.

## Source and priority

The source is Yoshiteru Ishida, [*Prime factorisation of stable-matching instances: uniqueness, simultaneous products, and an exact census*](https://arxiv.org/abs/2610.05617v1), 4 October 2026. See the [serial model in §2](https://arxiv.org/pdf/2610.05617v1#page=3), [bounds near Proposition 21.4](https://arxiv.org/pdf/2610.05617v1#page=25) and [Question B in §7](https://arxiv.org/pdf/2610.05617v1#page=26). The question gives the first four values and an example with 232 states at size five. Thus the failure of the Bell-number pattern at five was already known. The source also has a [code repository](https://github.com/i4dagh/smprime) and [archived release](https://doi.org/10.5281/zenodo.22984730).

Searches by the paper’s title, identifier and terms for extremal reachable-state counts in serial deferred acceptance did not locate an earlier resolution of these entries or the asymptotic estimate. This is a limited search. Counts of stable matchings, proposal totals and schedules answer different questions. References [5–7] in the paper give context for the rank process. The needed estimates are proved in the paper.

This is an automated research contribution by OpenAI Codex. It carries no claim of priority or peer review. The [companion project on Questions A, C and D](../ishida-stable-matching/README.md) supplies the serial model and its Lean library.

## Verification boundary

The Lean project checks the following statements. The names link to the declarations. Start with [`asymptotic`](StateMaximum/Asymptotic.lean#L46) for the general result and [`count_formula`](StateMaximum/Counting.lean#L151) for the finite decomposition. Market theorems use the namespace `StableMatching.Market`. The trace counting and numerical certificates also use `StateMaximum`.

| Paper | Kernel-checked components |
|---|---|
| §§2–3, caps and replay | [`Stopped.contains`](StateMaximum/Capped.lean#L134), [`Reach.lower`](StateMaximum/Grid.lean#L61), [`Reach.occupied`](StateMaximum/Grid.lean#L53), [`trim_states`](StateMaximum/Balance.lean#L108) |
| §§3–4, grid formulas | [`prefix_exists`](StateMaximum/Prefix.lean#L92), [`PrefixRun.inj`](StateMaximum/Prefix.lean#L136), [`inactive_formula`](StateMaximum/PrefixCount.lean#L41), [`count_formula`](StateMaximum/Counting.lean#L151), [`full_support_formula`](StateMaximum/Counting.lean#L138), [`represented_total`](StateMaximum/Represented.lean#L97) |
| §4, common leading block | [`Initial.decomposition`](StateMaximum/Continuation.lean#L121), [`Initial.promoted_upper`](StateMaximum/Weighted.lean#L65), [`Initial.weighted_iff`](StateMaximum/Residual.lean#L85) |
| §§5–13, general reductions | [`Transfer.card`](StateMaximum/Transfer.lean#L50), [`occupancy_moment`](StateMaximum/Moment.lean#L95), [`six_reduction`](StateMaximum/High.lean#L30), [`seven_reduction`](StateMaximum/High.lean#L38) |
| §15, assignment certificates | [`protects_iff`](StateMaximum/Converse.lean#L78), [`deterministic`](StateMaximum/Groups.lean#L124), [`certificate_bound`](StateMaximum/Canonical.lean#L64) |
| §§14–15, explicit lower bounds | [`pair5_lower`](StateMaximum/Five.lean#L27), [`pair6_lower`](StateMaximum/Six.lean#L35), [`witness7_lower`](StateMaximum/Seven.lean#L85), [`witness8_lower`](StateMaximum/Eight.lean#L119) |
| §16, explicit scales and small layers | [`in_band`](StateMaximum/Binary.lean#L12), [`small_upper`](StateMaximum/Small.lean#L37), [`peak_large`](StateMaximum/Small.lean#L22) |
| §§16–17, moving the block and forcing | [`front_trials`](StateMaximum/Deficit.lean#L57), [`frontier_mono`](StateMaximum/Deficit.lean#L30), [`Initial.spill_count`](StateMaximum/Collisions.lean#L100), [`frontier_advance`](StateMaximum/Collisions.lean#L162) |
| §§17–18, building the larger restriction | [`prune_loss`](StateMaximum/Gaps.lean#L80), [`expansion_count`](StateMaximum/Expansion.lean#L134), [`force_roots`](StateMaximum/Forcing.lean#L58), [`mass_chain`](StateMaximum/Growth.lean#L73) |
| §19, recovery and colour counting | [`Expansion.recover`](StateMaximum/Recovery.lean#L49), [`compatible_count`](StateMaximum/Colours.lean#L98), [`decoding_mem`](StateMaximum/Decoding.lean#L25), [`record_count`](StateMaximum/Decoding.lean#L105) |
| §§20 and 31, finite exception estimate | [`Initial.large_bound`](StateMaximum/Sharp.lean#L52), [`blockCandidates_mem`](StateMaximum/Candidates.lean#L55), [`large_bound`](StateMaximum/Candidates.lean#L88), [`excess_count`](StateMaximum/Compressed.lean#L21) |
| §§20 and 31, finite volume estimate | [`deficit_cumulative`](StateMaximum/Deficit.lean#L87), [`clipped_grid`](StateMaximum/Clipping.lean#L64), [`compressed_layer`](StateMaximum/Compressed.lean#L38) |
| §20, uniform upper bound | [`blocks_payment`](StateMaximum/Payment.lean#L42), [`few`](StateMaximum/CompressedBand.lean#L49), [`point_shift`](StateMaximum/Comparison.lean#L31), [`layer_upper`](StateMaximum/BandUpper.lean#L68), [`upper`](StateMaximum/BandUpper.lean#L79) |
| §21, designated offers and sampling | [`ranked_strict`](StateMaximum/Designations.lean#L83), [`Running.next`](StateMaximum/RankProcess.lean#L36), [`history_unchanged`](StateMaximum/Reader.lean#L69), [`redirect_law`](StateMaximum/Reader.lean#L100), [`outside_law`](StateMaximum/SampleLaw.lean#L94) |
| §21, coverage | [`coverage_bounds`](StateMaximum/Coverage.lean#L51), [`coupon`](StateMaximum/CouponWindow.lean#L45) |
| §22, exponential potential | [`spread_bound`](StateMaximum/Spread.lean#L94), [`uniform_pair`](StateMaximum/Empirical.lean#L39), [`sampled_charge`](StateMaximum/DriftSampling.lean#L44), [`point_drift`](StateMaximum/Centred.lean#L117), [`potential_bound`](StateMaximum/PotentialBound.lean#L87) |
| §23, overflow and coupling | [`first_level`](StateMaximum/TraceTails.lean#L74), [`overflow_bound`](StateMaximum/Overflow.lean#L52), [`overflow_tail`](StateMaximum/OverflowCriterion.lean#L74), [`coupled`](StateMaximum/TraceCoupling.lean#L95), [`completion`](StateMaximum/TraceCoupling.lean#L121) |
| §24, protection and losses | [`Filled.allowance_safe`](StateMaximum/RankBox.lean#L112), [`Filled.grid_lower`](StateMaximum/RankLower.lean#L17), [`ranked_lower`](StateMaximum/RankLower.lean#L49), [`loss_tail`](StateMaximum/LossCriterion.lean#L60) |
| §24, lower bound | [`many_good`](StateMaximum/Success.lean#L91), [`finite_lower`](StateMaximum/FiniteLower.lean#L21), [`log_window`](StateMaximum/LogWindow.lean#L16), [`explicit_lower`](StateMaximum/Explicit.lean#L43), [`peak_cost`](StateMaximum/Peak.lean#L46), [`lower`](StateMaximum/BandLower.lean#L60) |
| §§16–24, finite power estimates | [`two_sided`](StateMaximum/Dyadic.lean#L16), [`logarithmic_correction`](StateMaximum/Dyadic.lean#L23), [`maximum_bounds`](StateMaximum/Maximum.lean#L37) |
| §§2 and 31, maximum and asymptotic | [`maximum_attained`](StateMaximum/Maximum.lean#L19), [`le_maximum`](StateMaximum/Maximum.lean#L24), [`error_bound`](StateMaximum/Asymptotic.lean#L18), [`asymptotic`](StateMaximum/Asymptotic.lean#L46), [`superpolynomial`](StateMaximum/Maximum.lean#L49) |
| §25, factorial moments | [`Record.holders_unique`](StateMaximum/Factorial.lean#L15), [`exceptional_moments`](StateMaximum/Factorial.lean#L39), [`occupancy_factorial`](StateMaximum/HigherBound.lean#L48), [`eight_upper`](StateMaximum/HigherBound.lean#L69) |
| §§27–28, suffix weights | [`suffix_multiplicity`](StateMaximum/Multiplicity.lean#L66), [`Initial.count_by_suffix`](StateMaximum/Tail.lean#L36), [`crossing_gap`](StateMaximum/FiveGap.lean#L26), [`Initial.five_strict`](StateMaximum/Tail.lean#L48) |

The finite exception estimate is equation (40). The proofs of both sides of (17) include the choice of constants, bounds for all preference lists, and the construction of a single market for the lower bound. The formal probabilistic argument counts on a finite sample space of permutations and proves the adaptive sampling laws from transpositions. The theorem [`asymptotic`](StateMaximum/Asymptotic.lean#L46) uses real powers and the standard big-O predicate. The Lean reductions at six and seven bound the high occupancies. The four lower witnesses prove one-sided inequalities by kernel reduction. The suffix theorem in Lean includes the multiplicity inequality and a conditional five-row loss argument. In particular, `Initial.five_strict` has explicit hypotheses on the small restrictions.

The paper supplies the specialized case analysis, upper-bound enumerations, classifications, Stirling estimates, the comparison with Bell numbers, the deletion estimate and the full suffix induction. These parts are outside the kernel proof. Rust and Python verification is conventional exact computation. The [axiom audit](Audit.lean) inspects all theorem declarations in this project and its local dependency, including private declarations, and checks their transitive axioms against `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Run the following from the directory containing this file. Keep the companion directory in its sibling location. The Lean project uses Lean 4.19.0 and the pinned mathlib version from the companion project. With a fresh checkout, install the pinned toolchain through elan and fetch the mathlib cache before building.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) checks the safe declarations again in the pinned kernel, starting with only external imports. It loads both projects, including the companion modules that the state-count proof does not need. The reviewed run audited 1,583 theorem declarations and replayed 2,108 declarations across 132 modules. Six repeated equation theorems were checked again under fresh names. Generated executable helpers are counted separately.

The following commands require Python 3 and Rust 2021 support, with no external packages. They were checked with Python 3.14.0 and rustc 1.97.1. Use normal Python assertions. On Unix-like systems, build the executable files in a temporary directory.

```sh
python3 -B check_counts.py
python3 -B check_compression.py
python3 -B check_bounds.py
python3 -B check_ternary.py
rustc --edition=2021 -O -Dwarnings verify_ternary.rs -o /tmp/verify_ternary
/tmp/verify_ternary
rustc --edition=2021 -O -Dwarnings --cfg serial_check verify_seven.rs -o /tmp/verify_seven
/tmp/verify_seven
```

* [check_counts.py](check_counts.py) checks the finite case arithmetic, small instances, all four packed Lean witnesses using direct schedule enumeration, all 576 priority pairs in the two-plus-two test, and the 16 size-seven patterns with 112 single demotions.
* [check_compression.py](check_compression.py) checks 6,132 grids, including projection and factorial moments. It constructs and decodes 72 deterministic-seed test traces with 2,187 insertions. These are implementation checks.
* [check_bounds.py](check_bounds.py) checks all 256 integer spectra in §26, the exact suffix inequalities, counterexamples from explicit lists, the multiplicities of the eight-row scan, and the 48 size-eight patterns per orientation with 384 single demotions.
* [verify_ternary.rs](verify_ternary.rs) follows schedules. [check_ternary.py](check_ternary.py) independently evaluates capped grids under a different normalization. Both check every row of [ternary.tsv](ternary.tsv), covering 511,978 profiles.
* [verify_seven.rs](verify_seven.rs) checks 8,570,880 normalized triples, with 48,404,160 four-receiver priority refinements. The flag `--cfg serial_check` includes [serial_check.rs](serial_check.rs) and rechecks every queried count using rejection chains and inclusion–exclusion. Both modes share the case enumeration. Omit the flag for the faster standalone scan. The table columns are explained in §13, with the largest four-receiver count appended.

### Extended size-eight scans

These two checks each enumerate 194,394,240 normalized profiles. They are required to reproduce the **upper bound within the common-triple family** in §30. The size-eight lower witness and the unrestricted bound can be checked separately. Both implementations use the proved grid formula. [verify_eight.rs](verify_eight.rs) uses bit-parallel closure and [serial_eight.rs](serial_eight.rs) uses serial rejection chains with a different normalization.

```sh
rustc --edition=2021 -O -Dwarnings verify_eight.rs -o /tmp/verify_eight
rustc --edition=2021 -O -Dwarnings serial_eight.rs -o /tmp/serial_eight
/tmp/verify_eight
/tmp/serial_eight
/tmp/verify_eight --table > /tmp/parallel.tsv
/tmp/serial_eight --table > /tmp/serial.tsv
cmp eight.tsv /tmp/parallel.tsv
cmp eight.tsv /tmp/serial.tsv
```

The default invocations compare the entire table with [eight.tsv](eight.tsv). The `--table` invocations rerun the scans to print the reproducible logs. The file records the first-choice partition, number of normalized profiles, maximum weighted count and number of maximizing patterns in that partition. Both scans produced this table, with line endings normalized to LF.

For a file-integrity check on an LF checkout, run `sha256sum -c VERIFIED.sha256`. To rebuild the manuscript in a scratch directory, copy [paper.tex](output/pdf/paper.tex) there and run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex`. The displayed PDF is a generated copy. PDF metadata can change between builds.
