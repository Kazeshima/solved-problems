# Six statistics on powered Catalan objects

[Paper](output/pdf/paper.pdf) · [LaTeX](paper.tex) · [Lean theorems](PoweredCatalan.lean) · [Independent enumeration](tests/brute.py)

**Lin and Fu’s [Conjecture 4.2](https://arxiv.org/pdf/2003.11813#page=11) holds at every length.** The proof includes two stronger distributions, formalized in Lean 4 from the definitions of the objects. The last-entry question, Conjecture 4.3, is a separate problem.

A permutation avoids `23-1-4` if it has no adjacent rise $u,v$ followed by letters $a,b$ in that order with $a<u<v<b$. An inversion sequence has $0\leq e_i<i$ and avoids `110` if it has no three positions $i<j<k$ with $e_i=e_j>e_k$. Every record comparison is strict.

## The two distributions

For each length and each choice of values, the two classes have equal counts when prescribing the **first six rows** of this table. The counts also agree when prescribing the **last six rows** instead.

| Statistic on the permutation | Statistic on the inversion sequence |
| --- | --- |
| Number of right-to-left minima | Number of zeros |
| Number of left-to-right minima | Number of positions with $e_i=i-1$ |
| Number of right-to-left maxima | Number of strict right-to-left minima |
| Number of ascents | Length minus the number of distinct entries |
| First letter | Last position with $e_i=i-1$ |
| Least ascent top $d$ | One plus the least missing nonnegative value $m$ |
| Set of right-to-left maximum values below $d$ | Set of $v+1$ for each strict right-to-left minimum value $v<m$ occurring exactly once |

Use $d=n+1$ if there is no ascent. In the empty case use zero for the first letter and last maximal position. The first four rows give the conjecture. The additional coordinates recover and extend the [five statistics of Beaton and Britt](https://arxiv.org/pdf/2612.16039#page=3), who proved the enumeration and the projection dropping the third row. [Hossain](https://2023.permutationpatterns.com/p/hossain.pdf) previously treated the conjecture at two ascents.

**The two refinements are incompatible.** At length four, `1342` matches `0011` in the first six rows and `0001` in the last six. Matching all seven rows would require two zeros, two repeats and an unrepeated value 1. This is impossible. The [Lean obstruction](PoweredCatalan/Incompatible.lean) needs only three of the rows.

## Proof guide

Cut the permutation at its minimum, writing it as $LxR$. All values in $R$ must be below the least ascent top of $L$. The right-to-left maxima of $L$ hidden by $R$ are then exactly the members of the last row of the table for $L$ that lie below the largest letter of $R$. This is why the set-valued identity enters the proof of the numerical one.

Encode inversion sequences by successive operations on an ordered list of units. A new unit is added on the left, or a consecutive group becomes one unit. Distinguish a unary operation on the current leftmost unit. Splitting a history around its rightmost surviving unit produces the same loss of distinguished operations as in the permutation split. Two changes of distribution on the right factor complete the induction. One preserves width. The other preserves all early distinguished labels by deleting and reinserting a specified operation.

| Step | Location |
| --- | --- |
| Literal permutation and inversion predicates | [Avoid](PoweredCatalan/Avoid.lean), [Peel](PoweredCatalan/Peel.lean), [membership equivalences](PoweredCatalan/Inversions.lean) |
| Histories and labels | [Paths](PoweredCatalan/Paths.lean), [Statistics](PoweredCatalan/Statistics.lean) |
| Right factor retaining width | [Reserve](PoweredCatalan/Reserve.lean), [Cut](PoweredCatalan/Cut.lean), [Pivot](PoweredCatalan/Pivot.lean) |
| Right factor retaining marks | [Surgery](PoweredCatalan/Surgery.lean), [Eligible](PoweredCatalan/Eligible.lean), [Marked](PoweredCatalan/Marked.lean), [Right](PoweredCatalan/Right.lean) |
| Split, inverse and gluing | [Weave](PoweredCatalan/Weave.lean), [Views](PoweredCatalan/Views.lean), [Joint](PoweredCatalan/Joint.lean), [Permutes](PoweredCatalan/Permutes.lean) |
| Simultaneous induction with arbitrary weights | [Distribution](PoweredCatalan/Distribution.lean) |
| History encoding and its statistics | [Construct](PoweredCatalan/Construct.lean), [RightMinima](PoweredCatalan/RightMinima.lean), [Repetitions](PoweredCatalan/Repetitions.lean), [ActiveFlags](PoweredCatalan/ActiveFlags.lean), [Inversions](PoweredCatalan/Inversions.lean) |
| Final cardinality statements | [PoweredCatalan.lean](PoweredCatalan.lean) |

## Reproducing the checks

This project uses Lean 4.19.0 and the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). With elan and Python 3.12, run from this directory.

```sh
sha256sum -c VERIFIED.sha256
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python tests/brute.py
python tests/histories.py
```

The [audit](tests/Audit.lean) checks the transitive dependencies of 711 theorem declarations and finds only `propext`, `Quot.sound` and `Classical.choice`. The [kernel replay](tests/Replay.lean) rechecks 995 declarations across 35 modules from the imported libraries. See the [audit log](tests/audit.log) and [replay log](tests/replay.log). The counts include generated declarations.

* [Direct checks](tests/brute.py) enumerate 409,114 words on each side through length nine, with 143,239 avoiders on each side at length nine. The tests compare the complete joint frequency tables.
* [History checks](tests/histories.py) test both right-factor identities over sparse alphabets and reconstruct 24,470 nonempty histories through length eight. Both scripts use only the standard library.
* To rebuild the manuscript, run `pdflatex -output-directory=.lake paper.tex` twice, then `python tests/typeset.py .lake/paper.pdf` with pypdf and ReportLab installed. The typesetting step adds the running heads and PDF navigation.

Automated research contribution. The source papers and their prior results are credited in the [manuscript](output/pdf/paper.pdf). Independent review is welcome.
