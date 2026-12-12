# State maximizers in deferred acceptance

[Paper](output/pdf/paper.pdf) · [LaTeX](output/pdf/paper.tex) · [Lean 4 proofs](MaximizerStructure.lean) · [Independent schedule checks](check.py)

In a balanced market with strict complete preferences, one free proposer makes one offer at a time. Fix the market and count distinct reachable states over all serial schedules, including both endpoints. A state consists of the offer counters and the currently held offers. Let $M(n)$ be the maximum of this count over all markets of size $n$ on each side.

**Every maximizer is doubly prime.** Every maximizer has a unique proposer who visits all receivers. Every complete schedule ends with the same offer. Deleting any one proposer leaves the same receiver unoccupied. These conclusions hold at all positive sizes.

## Source and scope

Yoshiteru Ishida asks for the unrestricted maximum in [§7, Question B](https://arxiv.org/pdf/2610.05617v1#page=26) of [*Prime factorisation of stable-matching instances: uniqueness, simultaneous products, and an exact census*](https://arxiv.org/abs/2610.05617v1), 4 October 2026. We use the [serial model in §2](https://arxiv.org/pdf/2610.05617v1#page=3) and [double primeness in §4](https://arxiv.org/pdf/2610.05617v1#page=13). See also the [original code](https://github.com/i4dagh/smprime).

The discussion of [Proposition 21.4](https://arxiv.org/pdf/2610.05617v1#page=25) reports doubly prime examples attaining the known small maxima. Theorem 1 proves necessity for **every** maximizer. In Ishida's terminology, input primeness excludes a partition into balanced blocks whose members all rank their own block first. Behavioural primeness excludes a nontrivial Cartesian product of the feasible histories on a partition of the actual proposal events. Double primeness requires both.

This is a structural contribution to Question B. The general exact value remains open. [The companion paper on state counts](../ishida-state-maximum/README.md) treats the asymptotic and gives exact results through size seven. [A further paper](../ishida-eight-rows/README.md) determines the value at eight. The number of stable matchings asked for in Question E is a separate statistic.

The first four maxima $2,5,15,52$ were known from Ishida's paper. We give an analytic proof and a restriction on equality at four. Searches by title, arXiv identifier and terms for extremal reachable-state counts in serial deferred acceptance did not locate an earlier proof of the all-size structural or shifted product results. This is a limited search. The paper and code are an automated contribution by OpenAI Codex with no claim of priority or peer review.

## Results

* **Insertion and deletion.** Move an unoffered receiver immediately before its proposer's terminal partner and put this proposer last at that receiver. Theorem 3 gives the exact count change from tests of old histories alone. Proposition 4 characterizes whether any old history is lost. For the matching, delete the proposer and find the unique vacant receiver. The insertion changes the matching exactly when the target is that receiver, in which case the count strictly falls.
* **Extension and extremizers.** If the terminal offer of a row is the only one at its destination and the row made $q$ offers, one can expand its terminal list to all $n$ receivers, preserve the final matching and retain all feasible counter vectors. The state count increases by at least $n-q$. The new market is doubly prime. Consequently even an inclusion-maximal family of feasible vectors can arise only from a doubly prime market. Proposition 7 also gives necessary restrictions after deleting all rows starting at a specified receiver.
* **Products.** Theorem 2 gives strict supermultiplicativity at every pair of positive sizes. The stronger bound is

$$
M(a+b)\ge M(a)M(b)+G(a)+G(b)+1,
\qquad G(n)=
\begin{cases}
0 & n=1,\\
4 & n=2,\\
9M(n)/8 & n=3,\\
21M(n)/16 & n\ge4 .
\end{cases}
$$

For a fixed real $c\ge0$, the following holds for every $a,b\ge1$ with $a+b\ge4$ precisely when $c\le\sqrt{86}-8$.

$$
(M(a)+c)(M(b)+c)\le M(a+b)+c.
$$

At the largest shift the only equality pairs are $(1,3)$ and $(3,1)$. The integer shift $1$ fails at both smaller totals.

* **Four rows.** In any maximizer a pair of receivers accounts for every first choice and every second choice that is actually reached. Write $N_h$ for the number of histories with $h$ occupied receivers. All three possibilities occur, and the histogram of a maximizer is forced by its first-choice partition.

| First-choice partition | $N_0$ | $N_1$ | $N_2$ | $N_3$ | $N_4$ |
|---|---:|---:|---:|---:|---:|
| $2+2$ | 1 | 6 | 33 | 11 | 1 |
| $3+1$ | 1 | 8 | 31 | 11 | 1 |
| $4$ | 1 | 15 | 25 | 10 | 1 |

## Checking the results

Keep [ishida-state-maximum](../ishida-state-maximum/) and [ishida-stable-matching](../ishida-stable-matching/) as siblings. The [Lake package](lakefile.toml) depends directly on the former, which in turn supplies the pinned matching model and mathlib. Run from this directory with Lean 4.19.0 and Python 3.10 or later.

```sh
sha256sum --check VERIFIED.sha256
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python3 -B check.py > /tmp/ishida-maximizer-checks.txt
cmp checks.txt /tmp/ishida-maximizer-checks.txt
```

All numbered statements of the paper are formalized. [Audit.lean](Audit.lean) checks every local theorem across all three projects, including private declarations, against the axiom list `propext`, `Classical.choice` and `Quot.sound`. The local run checked 2,142 theorems, including 302 private declarations. Of the 2,142, 559 belong to this package. [Replay.lean](Replay.lean) independently rechecks the safe declarations in the pinned kernel, starting with external dependencies. It replayed 2,776 declarations in 182 project modules, including nine repeated equation theorems under fresh names.

[check.py](check.py) uses the Python standard library and follows the serial scheduler directly. It tests all 46,673 labelled markets through size three and every one of their 215,808 insertions. It also checks the three four-row optimizers and a common starting example with insertions of each sign. See [checks.txt](checks.txt) for expected output. The matrices in the paper and the auxiliary program outputs illustrate the proof. Neither is used as an assumption by Lean.

## Formal proof map

Most results on individual markets are in `StableMatching.Market`, and results about the maximum are in `StateMaximum`. The unrestricted maximum is the one defined in [the companion package](../ishida-state-maximum/StateMaximum/Maximum.lean).

| Paper | Lean statements |
|---|---|
| Theorem 1 | [`maximizing_structure`](MaximizerStructure/Consequences.lean#L27) · [`maximizing_vacancy`](MaximizerStructure/Last.lean#L65) · [`Sole.complete`](MaximizerStructure/Augment.lean#L50) · [`Terminal.prime_extension`](MaximizerStructure/Augment.lean#L84) · [`Terminal.prime_of_maximal`](MaximizerStructure/Vectors.lean#L72) · [`deficit_bound`](MaximizerStructure/Consequences.lean#L44) |
| Theorem 2 | [`product_strict`](MaximizerStructure/Consequences.lean#L63) · [`product_scaled`](MaximizerStructure/Scaled.lean#L38) · [`admissible_iff`](MaximizerStructure/Four.lean#L126) · [`shift_tight`](MaximizerStructure/Tight.lean#L23) · [`small_failure`](MaximizerStructure/Consequences.lean#L110) |
| Theorem 3 | [`decomposition`](MaximizerStructure/Exact.lean#L20) · [`exact_count`](MaximizerStructure/Exact.lean#L54) · [`balance`](MaximizerStructure/Exact.lean#L69) |
| Proposition 4 | [`loss_iff`](MaximizerStructure/Loss.lean#L42) · [`growth`](MaximizerStructure/Growth.lean#L54) · [`matching`](MaximizerStructure/Growth.lean#L73) |
| Lemma 5 and last moves | [`Vacant.sole`](MaximizerStructure/Vacancy.lean#L72) · [`Terminal.vacant_iff`](MaximizerStructure/Last.lean#L32) · [`Terminal.last_iff`](MaximizerStructure/Last.lean#L17) · [`Terminal.unanimous_iff`](MaximizerStructure/Last.lean#L38) |
| Theorem 6 | [`occupied_iff`](MaximizerStructure/Preservation.lean#L20) · [`bonus_iff`](MaximizerStructure/Preservation.lean#L38) · [`preserved`](MaximizerStructure/Preservation.lean#L49) · [`matching_iff`](MaximizerStructure/Damage.lean#L66) · [`truncated`](MaximizerStructure/Damage.lean#L38) · [`new_winner`](MaximizerStructure/Damage.lean#L46) · [`damages`](MaximizerStructure/Damage.lean#L56) |
| Proposition 7 | [`EssentialBefore.witness`](MaximizerStructure/Essential.lean#L31) · [`Protected.after_deletion`](MaximizerStructure/Initials.lean#L40) · [`Protected.nonfirst`](MaximizerStructure/Initials.lean#L51) · [`Protected.intersection`](MaximizerStructure/Initials.lean#L74) · [`Protected.two_bidders`](MaximizerStructure/Initials.lean#L85) |
| Lemmas 8 and 9 | [`Represents.execute`](MaximizerStructure/Execute.lean#L16) · [`TwoPieces.boost`](MaximizerStructure/Boost.lean#L24) · [`together_second`](MaximizerStructure/Worst.lean#L82) · [`Protected.payout`](MaximizerStructure/Payout.lean#L79) |
| Occupancy and Lemma 10 | [`penultimate`](MaximizerStructure/Coatom.lean#L17) · [`board`](MaximizerStructure/Board.lean#L36) · [`energy_bound`](MaximizerStructure/Energy.lean#L98) · [`star`](MaximizerStructure/Star.lean#L16) · [`medium_two`](MaximizerStructure/Intermediate.lean#L47) · [`many_two`](MaximizerStructure/TwoLayer.lean#L31) · [`two_upper_duplicate`](MaximizerStructure/TwoLayer.lean#L87) |
| Theorem 11 and examples | [`exact_four`](MaximizerStructure/Four.lean#L114) · [`four_structure`](MaximizerStructure/Four.lean#L120) · [`four_histogram`](MaximizerStructure/Histogram.lean#L32) · [`pair22_four`](MaximizerStructure/Tables.lean#L43) · [`pair31_four`](MaximizerStructure/Tables.lean#L54) · [`common_four`](MaximizerStructure/Tables.lean#L65) |

The proof of (2) clears denominators. In [`product_scaled`](MaximizerStructure/Scaled.lean#L38), `bonus n` is $16G(n)$. This scalar quantity is distinct from the per-history predicate used for Theorem 3.
