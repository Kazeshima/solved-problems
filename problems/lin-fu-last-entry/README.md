# The last entry of a powered Catalan object

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean theorems](LastEntry.lean) · [Independent enumeration](tests/brute.py)

**Lin and Fu’s [Conjecture 4.3](https://arxiv.org/pdf/2003.11813#page=11) holds at every length.** For every $n,d,j$, the following two counts agree.

* Permutations $\pi$ of $[n]$ avoiding `23-1-4` with $n-\pi_n=d$ and $j$ right-to-left maxima.
* Inversion sequences $e$ avoiding `12-0` with $e_n=d$ and $j$ strict right-to-left minima.

The last-letter convention matters. The permutation statistic is the number of letters greater than the last letter. The sequence statistic reads the last entry itself. Both take value zero on the empty object.

## Pattern conventions

A permutation in the first class has no adjacent rise $u,v$ followed by letters $a,b$ in that order with $a<u<v<b$. An inversion sequence satisfies $0\le e_i<i$. In the second class an adjacent rise $u,v$ cannot be followed later by anything less than $u$. A third class, avoiding `110`, forbids $e_i=e_j>e_k$ at arbitrary $i<j<k$.

## What the proof retains

The [entry point](LastEntry.lean) states four equalities of finite cardinalities. The first is the requested result. The remaining three explain the passage through the third class.

| Lean theorem | Two classes | Matched statistics |
| --- | --- | --- |
| `conjecture_4_3` | `23-1-4` and `12-0` | Last entry and right record count |
| `four_statistics` | `23-1-4` and `110` | The same two plus left minimum count and ascents, corresponding to the number of positions with $e_i=i-1$ and the length minus the distinct-letter count |
| `proposition_3_4` | `110` and `12-0` | Last entry, zero count and right minimum count, as in [Lin and Fu’s Proposition 3.4](https://arxiv.org/pdf/2003.11813#page=9) |
| `value_statistics` | `110` and `12-0` | All of the preceding row and the set of positive right minimum values. Every nonempty inversion sequence also has zero as a record value |

The full right maximum value set on the permutation side can have different multiplicities from the reflected set $\{n-v:v\text{ is a right minimum value of }e\}$. The first failure occurs at length nine. For $\{6,7,9\}$ the counts are **3,174 and 3,173**. The two extra coordinates of `four_statistics` also fail on moving to `12-0` at length four. These are separate [finite checks](tests/brute.py).

## Proof guide

[Beaton and Britt](https://arxiv.org/pdf/2612.16039#page=3) proved the powered Catalan enumeration and a joint distribution on permutations and histories. The [companion proof of Conjecture 4.2](../lin-fu-powered-catalan/) keeps track of selected record values. This project imports that proof as a local Lake dependency. Both projects are included in the axiom audit and the kernel replay.

The proof tests inequalities on the last letter. For permutations, splitting at the minimum produces a weighted sum over subsets with a moving threshold. For `110` sequences, the first step that promotes the last zero determines the last entry. Proving equality of the resulting transfer matrices requires a change from row tails to column entries. A separate elementary cut at the last zero or one transfers the result to the original `12-0` class.

| Part | Source |
| --- | --- |
| Product with a moving threshold | [Convolution](LastEntry/Convolution.lean), [Derivation](LastEntry/Derivation.lean) |
| Operators and row to column identity | [Columns](LastEntry/Columns.lean), [Transfer](LastEntry/Transfer.lean), [Transpose](LastEntry/Transpose.lean) |
| Four counting laws and their use | [Interface](LastEntry/Interface.lean), [Kernel](LastEntry/Kernel.lean), [Threshold](LastEntry/Threshold.lean) |
| Verification of the counting laws | [WeighCuts](LastEntry/WeighCuts.lean), [PermWeights](LastEntry/PermWeights.lean), [LastSplit](LastEntry/LastSplit.lean) |
| Last tick and coefficient extraction | [LastDigit](LastEntry/LastDigit.lean), [Accumulated](LastEntry/Accumulated.lean), [Coefficients](LastEntry/Coefficients.lean) |
| Literal vincular avoidance and binomial sums | [Vincular](LastEntry/Vincular.lean), [LowCut](LastEntry/LowCut.lean), [Binomial](LastEntry/Binomial.lean), [EndSteps](LastEntry/EndSteps.lean) |
| Joint record value sets | [RecordValues](LastEntry/RecordValues.lean), [VincStep](LastEntry/VincStep.lean), [Transport](LastEntry/Transport.lean) |

## Reproducing the checks

Use the repository checkout with both sibling directories present, Lean 4.19.0 and Python 3.12. Run from this directory.

```sh
sha256sum -c VERIFIED.sha256
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python tests/brute.py
python tests/operators.py
```

* The [axiom audit](tests/audit.log) covers 1,253 theorem declarations and finds only `propext`, `Quot.sound` and `Classical.choice`. The [kernel replay](tests/replay.log) rechecks 1,668 declarations across 72 modules, including generated declarations.
* The [direct enumeration](tests/brute.py) checks 409,114 words per family through length nine. The [operator tests](tests/operators.py) check 7,500 row and column identities, 1,100 signed weighted comparisons and 16,447 prefixes. Both use only the standard library.
* For the manuscript, run `pdflatex -output-directory=.lake paper.tex` twice, then `python tests/typeset.py .lake/paper.pdf` with pypdf and ReportLab installed.

Automated research contribution. The results are open to independent review. This argument proves distributional identities. It leaves the construction of a direct permutation growth rule suggested after Conjecture 4.3 as a separate question.
