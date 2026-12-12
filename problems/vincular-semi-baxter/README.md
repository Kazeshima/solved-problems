# Two generating trees for the semi-Baxter numbers

[Read the paper](output/pdf/paper.pdf) · [TeX source](paper.tex) · [Lean entry point](SemiBaxter.lean) · [Theorem statements](tests/audit.log) · [Kernel replay](tests/replay.log)

## Problems and results

Andrew Baxter and Mark Shattuck asked in [Conjecture 22(2)](https://doi.org/10.4310/JOC.2015.v6.n1.a2) whether `14-2-3` and `2-14-3` have equal avoidance counts. Nicholas Beaton and Nathan Britt stated this together with two known equivalences in [Conjecture 6.1(1)](https://arxiv.org/pdf/2612.16039#page=18).

**For every size, the four classes have the same joint distribution of the full record vector and the number of legal insertion sites.** In particular their sizes agree. They begin with 1, 1, 2, 6, 23, 104, 530, 2,958, 17,734 and 112,657 at sizes 0 through 9. The positive-size terms are the semi-Baxter numbers.

| Forbidden pattern | Letter inserted | Entries recorded | Order of bits |
| --- | --- | --- | --- |
| `2-14-3` and `2-41-3` | New maximum | Left-to-right minima | Decreasing value |
| `14-2-3` | New minimum | Right-to-left maxima | Increasing value |
| `3-2-14` | New minimum | Left-to-right maxima | Increasing value |

An entry contributes a one exactly when it is a record. A legal site is a gap where insertion preserves avoidance. Dashes in a pattern allow a gap of length zero or more. Letters with no dash between them must be adjacent.

For example, with record vector `0101`, each class at size four has one permutation apiece with three, four and five sites. Their actual permutations appear on page 2 of the paper.

The equivalences within each pair were known. See [Kasraoui, Corollary 1.7(b)](https://arxiv.org/pdf/1201.4317#page=5), [Bouvel, Guerrini, Rechnitzer and Rinaldi, Corollary 6](https://arxiv.org/pdf/1702.04529#page=7), and [Baxter and Shattuck, §6](https://doi.org/10.4310/JOC.2015.v6.n1.a2) together with word reversal. The argument here connects the two pairs.

Beaton and Britt also asked for `13-24` ≡ `24-13` in part (2). **This is a prior result** of [Anisse Kasraoui, Corollary 1.7(c)](https://arxiv.org/pdf/1201.4317#page=5). A separate formalization proves an involution on words that exchanges the two occurrence predicates at each fixed quadruple of values.

## How the proof works

For the first two patterns, a pair of integers suffices to predict all future insertions. For the other two, keep the positive sizes of arbitrarily many blocks, each ending at a right-to-left minimum in a working orientation. Count the walks from each label by length and by the final number of active letters, which is one less than the number of legal sites.

The central calculation takes place in formal series with coefficients in the endomorphism ring of the integer polynomials in $x$. If $X$ multiplies by $x$ and $Kx^k=1+\cdots+x^{k-1}$ with $K1=0$, a series defined by its columns for the block rule satisfies

$$ C=I+tXC(C+K). $$

The operator order matters. This identity lets us solve both walk recursions with the same initial column. Each parent also has one boundary child whose continuation series depends only on the active count and agrees across both rules. This gives the full record vector by induction.

## Formal scope

The results below are unconditional for all natural sizes, including zero. The proof uses the actual permutations of `List.range' 1 n` and the adjacent factors specified by the patterns. No external enumeration theorem is assumed.

| Statement | File |
| --- | --- |
| Four original predicates | [Raw.lean](SemiBaxter/Raw.lean) |
| The legal site count, defined by insertion and avoidance | [Extensions.lean](SemiBaxter/Extensions.lean) |
| The common operator equation | [Equation.lean](SemiBaxter/Equation.lean) |
| Equality of the walk polynomials | [StackWalk.lean](SemiBaxter/StackWalk.lean) |
| Ordinary and site-refined counts | [Wilf.lean](SemiBaxter/Wilf.lean) |
| Joint law `SemiBaxter.joint` | [Joint.lean](SemiBaxter/Joint.lean) |
| Run involution and the other equivalence | [TraceFlip.lean](SemiBaxter/TraceFlip.lean) and [Kasraoui.lean](SemiBaxter/Kasraoui.lean) |

The separate count recurrence in the paper is quoted from [Bouvel et al., Proposition 13](https://arxiv.org/pdf/1702.04529#page=10). We check the specialization numerically. It is not used in the formal proof.

## Reproduction

Use Lean and Mathlib 4.19.0, pinned in this folder, and Python 3.10 or later. Run inside this directory.

```sh
lake exe cache get
lake build
lake env lean tests/Audit.lean
lake env lean --run tests/Replay.lean
python tests/walks.py
python tests/brute.py
python tests/trace.py
```

[Audit](tests/Audit.lean) follows transitive dependencies of all project theorems, including private declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. [Replay](tests/Replay.lean) rechecks project declarations in the pinned kernel starting with external dependencies. The recorded run audits 543 theorem declarations and replays 790 declarations across 38 project modules.

- [Walks](tests/walks.log) compares both distributions and the published recurrence through size 17.
- [Direct enumeration](tests/brute.log) scans all 409,114 permutations through size 9 and all 536,060 legal insertions from parent sizes 0 through 8. It checks the ordered child labels, the joint law and the two-rise count symmetry.
- [Run test](tests/trace.log) checks the involution and multiplicities at fixed values on the same permutations and all 488,281 words of length at most eight on five letters.

To rebuild the typeset article, install pdfLaTeX with Latin Modern, then the Python packages `pypdf` and `reportlab`. After the Lake build, run

```sh
pdflatex -output-directory=.lake paper.tex
pdflatex -output-directory=.lake paper.tex
python tests/typeset.py .lake/paper.pdf
```

[VERIFIED.sha256](VERIFIED.sha256) covers the reviewed sources, logs and PDF in this directory. The [workflow](../../.github/workflows/verify-vincular.yml) verifies these hashes and reruns the proofs and independent checks.

Prepared with OpenAI Codex for the Solved problems collection. No claim of priority or independent peer review is intended.
