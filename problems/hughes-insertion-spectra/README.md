# Insertion-degree spectra of binary languages

[Read the paper](output/pdf/paper.pdf) · [LaTeX source](output/pdf/paper.tex) · [Lean theorems](DegreeSpectrum.lean) · [Check the finite example](check_example.py)

Charles E. Hughes asked whether the attainable minimum insertion degrees always form an initial interval, and whether competition between different source pairs can erase an entire degree. **The answers are no and yes, respectively.** Every nonempty set of positive integers containing $1$ is a spectrum, even on a binary alphabet. The empty spectrum occurs for empty languages.

## Public questions

- Charles E. Hughes, [*Undecidability of Adjacent Equality for Insertion, Shuffle, and Crossover Language Operations*](https://arxiv.org/abs/2608.27755v2), gives the [factorization in §2](https://arxiv.org/pdf/2608.27755v2#page=2) and poses [§11, Conjecture 1](https://arxiv.org/pdf/2608.27755v2#page=8) and [§11, Problem 1](https://arxiv.org/pdf/2608.27755v2#page=9). His Theorem 9 supplies the unary-source singleton argument, proved here in Lean for the positive binary case.
- Haobo Ma, Wenlin Zhang and Charles E. Hughes, [*Block-exchange descent for insertion: commuting projections and minimum masks*](https://arxiv.org/abs/2610.39941v1), list representation erasure among the [remaining open questions in §10](https://arxiv.org/pdf/2610.39941v1#page=18). Their iteration-depth theorem concerns the number of successive operations. Our degree counts insertion slots within one operation.

The finite example refutes the premise of Hughes's finite-to-arbitrary implication in §11, Problem 2. This work does not resolve §11, Conjecture 2 for an arbitrary single pair of words, or the general block-exchange descent question. A search of the cited preprints and related public literature on 12 December 2026 did not locate an earlier resolution of the language-level questions. This is not a claim of priority. OpenAI Codex generated this contribution.

## A counterexample in five letters

At stage $k$, split an inserted word $u$ into $k$ pieces and a base word $v$ into $k+1$ pieces, allowing empty pieces. Interleave them starting and ending with a base piece. An output's degree is the least positive stage at which **any** permitted pair produces it.

Take the inserted words `0` and `000`. The 19 bases have exactly two ones and one of three zero patterns.

| Zeros in a base | Number of bases |
| --- | ---: |
| None | 1 |
| Exactly two, adjacent | 3 |
| Exactly four, unrestricted | 15 |

The word `01010` has degree three. Its only source pair is `000` and `11`. Each zero occupies a separate gap. Every other output has degree one. For example, `00110` costs two slots from `000` and `11`, but inserting a single trailing `0` into `0011` costs just one.

The first possible missing degree is $2$. Any word witnessing a degree $r>1$ needs at least $r$ inserted letters and $r-1$ separating base letters. Thus five letters attain the minimum possible witness length above a gap. A one-letter alphabet permits only degree one for nonempty shuffles. These statements concern the witness and alphabet, with no claim that the two language sizes are minimal.

## Stronger conclusions

- For any nonempty finite prescribed spectrum $S$ containing $1$, set $M=\max S$. One inserted word $0^M$ suffices. Every base can have the same length $2M(M+1)$, and each individual source pair realizes exactly $\{1,\ldots,M\}$. The paper gives the exact number of bases in this construction.
- Every prescribed pattern of strict inclusions between consecutive positive stages occurs. For example, even regular languages can have infinitely many equalities alternating with infinitely many strict inclusions. Take the positive odd powers of zero as inserted words and all bases containing a one and either no zeros or an adjacent pair of zeros.

## Formal verification

Lean 4.19.0 and the standard library suffice. Run these commands in this directory.

```sh
sha256sum -c VERIFIED.sha256
lake build
lake env lean Audit.lean
python check_example.py
python check_homogeneous.py
```

The [second enumeration](check_homogeneous.py) checks the base counts, the one-slot languages and the minimum target degrees of all six levels with $1\le M\le3$.

[Audit.lean](Audit.lean) prints the main statements and checks the transitive axiom dependencies of all 246 theorems in the project modules, including private lemmas. The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Both Python checks use the standard library. The [first enumeration](check_example.py) visits all 1,498 masks for the 38 source pairs independently of the gap-vector proof. It finds 69 words of degree one and the sole degree-three word `01010`. All 54 distinct words of singleton degree two drop to degree one.

| Mathematical statement | Lean source |
| --- | --- |
| Recursive factorization and positive minimum degree | [`Insert`, `Stage`, `Exact`, `Spectrum`](DegreeSpectrum/Core.lean#L20) |
| The gap counts follow from factorization and each changed gap costs one slot | [`Insert.gapCost`](DegreeSpectrum/Gaps.lean#L205) · [`Raise.realize`](DegreeSpectrum/Gaps.lean#L230) |
| Positive unary inserted word over the binary alphabet | [`singleton_spectrum`](DegreeSpectrum/Packing.lean#L44) |
| Classification for arbitrary and finite languages | [`classification`](DegreeSpectrum.lean#L48) · [`finite_classification`](DegreeSpectrum.lean#L63) |
| Equal-length bases, one inserted word and identical singleton spectra | [`finite_homogeneous`](DegreeSpectrum.lean#L80) · [deletion lemma](DegreeSpectrum/Protection.lean#L93) |
| Prescribed strict transitions | [`strict_iff`](DegreeSpectrum.lean#L96) · [`arbitrary_profile`](DegreeSpectrum.lean#L108) |
| Finite example and its unique degree-three word | [`Example.finite_erasure`](DegreeSpectrum.lean#L151) · [`Example.unique_degree_three`](DegreeSpectrum.lean#L181) · [`Example.plateau`](DegreeSpectrum.lean#L205) |
| Sharp minimum length above a gap | [`above_gap_min_length`](DegreeSpectrum/Length.lean#L65) |

The formal statements use words of type `List Bool`, predicates for languages, and a finite list cover for finiteness. The zero-slot constructor is a recursion base. The degree is always positive. The paper's count of the bases in the equal-length construction, regular-language observation and unary-alphabet observation are elementary written arguments outside the Lean claims.

## Rebuilding the paper

In [the paper directory](output/pdf/), use Python with ReportLab to draw the vector figure and pdfLaTeX to typeset the note.

```sh
python draw_example.py
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
