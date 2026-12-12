# Singleton insertion spectra with one exceptional letter

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Marker.lean) · [Axiom audit](Audit.lean) · [Independent check](verify.py)

**Whenever either source has at most one letter different from a fixed letter $x$, the singleton insertion spectrum is an initial interval.** The exceptional letter can occur anywhere. The other word and the alphabet are unrestricted. This is a partial answer to Hughes's Singleton No-Gap conjecture.

## Problem and scope

Write $u$ for the inserted word and $v$ for the base. A mask labels each letter of a shuffle by its source, so that each source is read in order. The degree of the shuffle is the minimum number of inserted-source runs across *all* its masks, with a floor of one. Write $D(u,v)$ for the set of degrees of all shuffles. Empty sources are allowed.

- Charles E. Hughes asks whether $D(u,v)$ always consists of all integers from one to its maximum in [arXiv:2608.27755v2, Section 11, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9). Theorem 9 there covers unary inserted words.
- Haobo Ma, Wenlin Zhang and Charles E. Hughes prove exact exchanges when either word is unary in [arXiv:2610.39941v2, Theorem 4](https://arxiv.org/pdf/2610.39941#page=6). [Section 10](https://arxiv.org/pdf/2610.39941#page=18) asks for descent by exchanging whole runs in some minimum mask of each output of degree greater than one.
- [The companion proof](../hughes-singleton-no-gap/) handles an exceptional letter at either end of either source. It also shows that degree two occurs whenever a larger degree occurs. This project imports both facts.

The unrestricted interval problem and the stronger general question about minimum masks remain open. No priority claim is intended.

## Bounds and equality cases

Fix $M=x^p y x^q$ with $y\ne x$, and let $V$ be the other word. Write $s(A)$ for the number of non-$x$ letters in $A$, and $s=s(V)$. A **window** with parameters $a,b$ is a decomposition $V=A y^i B$ with $i\ge0$, such that $A$ does not end in $y$, $B$ does not start with $y$, $s(A)\ge a$ and $s(B)\ge b$.

| Spectrum | Bound on its maximum | Criterion for equality in the length bound |
|---|---|---|
| $D(M,V)$ | $\min(p+q+1,s+1)$ | $p+q+1$ occurs exactly when there is a window with parameters $p,q$. |
| $D(V,M)$ | $\min(p+q+2,\max(2,s+1))$ | If $p,q>0$, then $p+q+2$ occurs exactly when there is a window with parameters $p+1,q+1$. |

For $s\ge2$ there is also a criterion for $s+1\in D(V,M)$. Either $V=A z x^{i+1}$ with $z\ne x$, $i\ge0$, $h=s(A)\le p$, and

$$
z=y\ \text{and}\ i\le q\quad\Longrightarrow\quad A\ \text{does not end in}\ x^{p-h},
$$

or this condition holds for the reversal of $V$ with $p,q$ interchanged. Every word ends in $x^0$. Either condition also implies $s\in D(V,M)$.

The proof cuts a mask at the $y$ of $M$ and compares the enlarged $x$-gaps of $V$ seen from the two outer ends. It forces the parameters of any putative missing degree by considering three candidate positions for the marker. In the base orientation a separate argument handles outputs with all non-$x$ letters of $V$ on one side of the marker.

## Lean statements

The package uses Lean 4.19.0 and the standard library. The direct Lake dependency is [`hughes-singleton-no-gap`](../hughes-singleton-no-gap/), which in turn uses [`Singleton.Blocks`](../hughes-singleton-insertion/Singleton/Blocks.lean). The latter defines the common slot relation `Hughes.Insert` and positive minimum `Hughes.Exact`. All results listed here are in `Hughes.Gap`.

| Topic | Main declarations |
|---|---|
| Gap comparison and charges | [`Expansion.mono`](Marker/Charge.lean), [`marked_lower`](Marker/Masked.lean), [`FreeFirst.cost`](Marker/Free.lean) |
| Testing all marker placements | [`Side.pay`](Marker/Side.lean), [`certify`](Marker/Certificate.lean), [`certify_base`](Marker/BaseCertificate.lean) |
| Missing degrees | [`Absent.necessary`](Marker/Obstruction.lean), [`Absent.boundary`, `below_boundary`](Marker/Select.lean), [`window_witness`](Marker/Interval.lean) |
| Inserted marker | [`marker_bound`](Marker/Place.lean), [`full_iff`](Marker/Maximum.lean), [`marker_interval`](Marker/Interval.lean) |
| Base marker | [`base_marker_bound`](Marker/BaseMaximum.lean), [`base_full_iff`, `base_interior`](Marker/BaseWindow.lean), [`edge_iff`, `exterior`](Marker/Exterior.lean) |
| Interval for either source | [`base_marker_interval`, `either_marker_interval`](Marker/Both.lean) |

To reproduce the checks, run the following commands from this directory in a checkout containing the two sibling packages.

```sh
lake build
lake env lean Audit.lean
python3 verify.py
```

[Audit output](logs/audit.txt) records 665 theorem declarations including private and generated declarations and the imported project modules. The transitive axiom check allows only `propext`, `Classical.choice` and `Quot.sound`. The 31 named claims are also checked separately.

[Enumeration output](logs/checks.txt) covers $x=0$, $y=1$, $0\le p,q\le4$, combined length at most 15 and both orientations. It tests every binary $V$ of length at most eight and every ternary $V$ of length at most five subject to these bounds. Together the two overlapping test sets account for 19,870,706 masks. The check computes both minimum costs independently for each output, verifies the interval, bounds and criteria, and reproduces the paper's examples.

Build the paper with `tectonic paper.tex`. The [file digests](VERIFIED.sha256) use LF for text and cover the supplied PDF binary. An automated assistant prepared the paper, formalization and check program.
