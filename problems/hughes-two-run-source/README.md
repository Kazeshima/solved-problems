# Singleton insertion spectra with a two-run source

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean entry point](Transition.lean) · [Axiom audit](Audit.lean) · [Independent check](verify.py)

**Whenever either source consists of at most two constant runs, the singleton insertion spectrum is an initial interval.** The other word and alphabet are unrestricted. For two positive runs we also give a score that determines the maximum to within one. Both endpoints occur at arbitrarily large scores.

## Question and scope

A mask describes a shuffle $w$ of the inserted word $u$ and base $v$ by labeling each output position with its source. Its cost is the number of runs of the inserted tag, with a floor of one. Write $D(u,v)$ for the set of minimum costs of all shuffles, minimizing over every mask of each output.

- Charles E. Hughes asks whether $D(u,v)$ is always an initial interval in [arXiv:2608.27755v2, §11, Conjecture 2](https://arxiv.org/pdf/2608.27755v2#page=9). Theorem 9 there treats unary inserted words.
- Haobo Ma, Wenlin Zhang and Charles E. Hughes cover unary words in either role in [arXiv:2610.39941v2, Theorem 4](https://arxiv.org/pdf/2610.39941#page=6). [Section 10](https://arxiv.org/pdf/2610.39941#page=18) asks the stronger question of descent by an exchange from some minimum mask.
- The [first companion note](../hughes-singleton-no-gap/) handles the case of at most two constant runs in **both** sources. The [single-marker note](../hughes-singleton-marker/) handles one letter differing from a fixed letter in either source and develops the gap-counting tools used here.

This is a partial answer to the singleton conjecture. The general interval and minimum-mask descent questions remain open. No priority claim is intended.

## Bounds

Take $M=x^p y^q$ with $x\ne y$, $p,q>0$. Write $D_0=D(M,V)$ and $D_1=D(V,M)$. Let $s_x(A)$ count the letters in $A$ different from $x$, and similarly for $y$.

For $\delta\in\{0,1\}$, take the maximum $I_\delta$ of

$$
\min(p+\delta,s_x(L))+\min(q+\delta,s_y(R))-\delta
$$

over cuts $V=LR$ with $s_x(L),s_y(R)>0$. Use zero when there is no such cut. Set

$$
H_\delta=\max\big(1,I_\delta,\min(q+\delta-1,s_y(V)-\delta),\min(p+\delta-1,s_x(V)-\delta)\big).
$$

Subtractions can be truncated at zero. Then

$$
\{1,\ldots,H_\delta\}\subseteq D_\delta\subseteq\{1,\ldots,H_\delta+1\}.
$$

With the counts available, a single pass through the cuts computes $H_\delta$ by updating the two counts. The Python check uses this scan. The Lean definition uses the equivalent direct counts on lists. If $V=z^n$ for a third letter $z$ and $n\ge2$, then $H_\delta=\min(p+q+\delta,n-\delta)$ while $\max D_\delta=\min(p+q+\delta,n+1-\delta)$.

For an interior witness, add letters to constant gaps from both ends of a cut and leave both innermost gaps unchanged. Every mask must then read the same number of letters from each source at the displayed output cut. For a degree beyond the interior bound, the proof either uses an alternating factor from the companion note or forces the first $y$ of $M$ by the choice of a prefix. In the main exterior case it doubles the $y$ at exactly the end of a native $y$-run. Reading that prefix with a different mask would require the next letter to be $y$ when neither source can supply it.

## Formalization and verification

The package uses Lean 4.19.0 and its standard library. The direct dependency is [hughes-singleton-marker](../hughes-singleton-marker/), which uses [hughes-singleton-no-gap](../hughes-singleton-no-gap/) and, transitively, the [slot definitions](../hughes-singleton-insertion/Singleton/Blocks.lean). In `Hughes.Gap.Transition`, `side = false` means $M$ is inserted, and `side = true` means $M$ is the base.

| Topic | Main declarations |
|---|---|
| Tight expansions and the cut | [`Tight.cap`](Transition/Tight.lean), [`Tight.make`, `guarded`](Transition/Choose.lean), [`pin`](Transition/Pin.lean) |
| Interior witnesses | [`tight_exact`, `guarded_exact`, `interior`](Transition/Interior.lean) |
| Upper bounds | [`transition_slots`, `inside`, `first_merged`](Transition/Bound.lean), [`room_of_degree`](Transition/Room.lean) |
| The first letter of the second run | [`clash`, `locked`](Transition/Lock.lean), [`edge_degree`](Transition/Pay.lean), [`Tight.double`](Transition/Double.lean) |
| Exterior witnesses | [`simple_edge`, `doubled_edge`](Transition/Edge.lean), [`edge`, `attainable`](Transition/Edges.lean) |
| Score and sharpness | [`le_score`, `envelope`, `highest`](Transition/Score.lean), [`third_score`, `third_maximum`](Transition/Sharp.lean) |
| Interval for either source | [`Hughes.Gap.inserted_two_run`, `base_two_run`, `either_two_run`](Transition/Main.lean) |

To reproduce the checks, run the following commands in this directory with the three sibling projects present.

```sh
lake build
lake env lean Audit.lean
python3 verify.py
```

The [axiom audit](logs/audit.txt) traverses all 908 theorem declarations of the imported project modules, including generated and private declarations and the companion modules. It checks 28 named results separately and allows only `propext`, `Classical.choice` and `Quot.sound`.

The [enumeration](logs/checks.txt) covers $x=0$, $y=1$, $1\le p,q\le5$, all binary $V$ of length at most eight and ternary $V$ of length at most five, subject to combined length at most 14. It checks both orientations of each mask. The two overlapping domains account for 15,416,022 masks. The program checks the score and interval, tests 307,883 interior witnesses for agreement at the cut, verifies the first $y$ for 2,480 exterior witnesses and reproduces the paper's examples.

Build the paper with `tectonic paper.tex`. The [file digests](VERIFIED.sha256) use LF for text and cover the supplied PDF binary. An automated assistant prepared this note, formalization and check program.
