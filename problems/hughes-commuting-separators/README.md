# Two powers and exact block exchanges in singleton insertion

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Separation.lean) · [Axiom audit](Audit.lean) · [Independent check](verify.py)

**A degree-three minimum mask with commuting separators has an exact exchange, possibly after relabeling the same output.** A trace argument also classifies precisely which such masks need relabeling. Both results apply over any alphabet with arbitrary exterior contexts.

## The question

A mask describes a shuffle $w$ of the inserted word $u$ with a base word $v$ by labeling each letter with its source. Write $d_{u,v}(w)$ for the minimum number of runs of the inserted tag among all masks of $w$, with a floor of one. In particular $d_{u,v}(w)=1$ precisely when $v=A B$ and $w=A u B$.

Suppose $d_{u,v}(w)=3$ for the mask

$$
u=abc,\quad v=LPQR,\quad w=LaPbQcR.
$$

Exchanging either separator $P,Q$ with a neighboring inserted block gives an output of degree one or two. An exchange to degree two is *exact*. If all four successors have degree one the displayed mask is *bad*.

- Ma, Zhang and Hughes ask in [arXiv:2610.39941v2, §10](https://arxiv.org/pdf/2610.39941#page=18) whether every bad degree-three minimum mask has $ab,bc,P,Q$ all positive powers of a common primitive word. They check the classification through combined length 30. They also ask whether there is an exact exchange from some minimum mask of every output of degree greater than one.
- This stronger descent property would imply Hughes's [Singleton No-Gap conjecture](https://arxiv.org/pdf/2608.27755v2#page=9) that the set of insertion degrees for fixed $u,v$ forms an initial interval.
- The [companion proof](../hughes-singleton-insertion/) implements the repair of Ma, Zhang and Hughes under the common-period hypothesis and computes all four degrees after relabeling.

Here we prove the proposed classification under the single assumption $PQ=QP$. Thus the remaining question for that classification is precisely whether bad minimum masks force the two separators to commute. This hypothesis concerns the original two separators. The commuting projections in the title of Ma, Zhang and Hughes refer to blocks seen in a competing mask. The unrestricted classification, descent and interval questions remain open. No priority claim is intended.

## A rigidity theorem

Given words $x,y$ and nonempty $T$, consider

$$
d_{xy,L T^i R}(Lx T^i yR)=1,\qquad i>0.
$$

If this happens for two distinct positive exponents, even with entirely different contexts $L,R$, then $xT=Tx$ or $yT=Ty$. Either commutation suffices for all exponents. Otherwise at most one exponent permits degree one, and every other exponent gives degree two in every context. For any prescribed $k>0$, the words $T=01$, $x=0$, $y=1(01)^{k-1}$ give exactly the exception $k$.

The proof encodes letters by unimodular integer matrices. For a one-slot output the trace of the output matrix times the inverse base matrix equals the trace of the inserted matrix. This removes both external contexts from the equation. Two exponents force a singular commutator by a quadratic identity. Integrality and the trace bound on the matrix of $T$ force this commutator to vanish.

When $P,Q$ commute they are powers of the same primitive word. Applying the theorem to the two successors with inserted blocks $ab,c$ forces $ab$ to commute with that word, since $cQ=Qc$ would contradict minimality. The other two successors likewise force $bc$ to commute. In the bad case the companion proof now gives the relabeling $P=P_0b$ and $(P,Q)\mapsto(P_0,bQ)$ with exchange degrees $(2,1,1,2)$.

## Formalization and verification

The package uses Lean and Mathlib 4.19.0 and the sibling Lake package [hughes-singleton-insertion](../hughes-singleton-insertion/). Its [slot definitions](../hughes-singleton-insertion/Singleton/Blocks.lean) give `Hughes.Insert` and `Hughes.Exact`. The statements below are in `Hughes.Separation`.

| Topic | Main declarations |
|---|---|
| Matrix rigidity | [`M.quadratic`](Separation/Quadratic.lean), [`integral_zero`](Separation/Integral.lean), [`M.singular`](Separation/Singular.lean), [`M.coef_minor`](Separation/Continuants.lean), [`M.trace_rigid`](Separation/Trace.lean) |
| Encoding and contexts | [`encode_inj`](Separation/Encode.lean), [`middle_trace`, `two_powers`](Separation/Word.lean) |
| Exceptional exponent | [`unique_power`, `other_exponents`, `split_power`](Separation/Sharp.lean) |
| Minimum masks | [`root_commuting`](Separation/Roots.lean), [`exchange_cases`](Separation/Mask.lean), [`minimum.classify`, `commuting_iff`](Separation/Rigidity.lean) |
| Relabeling and exact descent | [`repair`, `commuting_descent`](Separation/Descent.lean) |

To reproduce the checks, run the following commands in this directory with the sibling package present.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
```

The [axiom audit](logs/audit.txt) traverses all 725 theorem declarations of the imported project modules, including generated and private declarations and the companion modules. It checks the 17 named claims separately and allows only `propext`, `Classical.choice` and `Quot.sound`.

The [enumeration](logs/checks.txt) checks 163,984 binary masks of combined length at most ten and 120,042 ternary masks of combined length at most eight, all with commuting separators. It also checks 972 periodic examples including 108 instances of the repair. For the two-power theorem it tests exponents one through four for 2,078 binary triples of words of length at most three and 1,326 ternary triples of words of length at most two, excluding commuting ends. It varies each exterior context independently up to length two and one respectively.

Build the paper with `tectonic paper.tex`. The [file digests](VERIFIED.sha256) use LF for text and cover the supplied PDF binary. An automated assistant prepared this note, formalization and check program.
