# Hearts and rectangles in two toothpick automata

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean imports](Toothpick.lean) · [Main theorems](Toothpick/Main.lean) · [Axiom audit](Audit.lean) · [Kernel replay](Replay.lean) · [Independent tests](check.py)

**Problem.** In September 2012 Omar E. Pol conjectured that hearts in the Q-toothpick automaton at stage $n+2$ count rectangular faces of area two in the ordinary toothpick automaton at stage $n$. The [formula in OEIS A188346](https://oeis.org/A188346) is dated 25 September. Pol restated it in a [comment on Nathaniel Johnston's article](https://njohnston.ca/2011/03/the-q-toothpick-cellular-automaton/) on 28 September and in the [definition of A187210](https://oeis.org/A187210) on 30 September. The [triangle A211008](https://oeis.org/A211008) states the conjecture in the reverse direction.

**Result.** We prove the conjecture for every $n\ge1$ by giving explicit inverse maps on the shapes. The equality extends to the empty straight pattern at $n=0$. In OEIS notation,

$$
\mathrm{A188346}(n+2)=\mathrm{A211008}(n,2).
$$

Both sides count shapes present at the given stage. A rectangular face has six unit boundary edges and no middle edge. Its count is zero for omitted entries in the first two rows of the triangle. We use straight sticks of length two, rescaling the [Applegate–Pol–Sloane process](https://arxiv.org/abs/1004.3036v2). The heart test has eight arcs and two empty positions in any of four rotations, following [Johnston's counting program](https://njohnston.ca/wp-content/uploads/2011/03/count_shapes.c).

## Why the time shift is two

Group the arcs into $2\times2$ blocks. On one side of the main diagonal, each block is a pair of rows or columns read from neighboring ordinary stick centers. The actual diagonal and one adjacent line have an explicit correction determined by when the ordinary pattern reaches its corners. Reflection supplies the other half. This reconstruction starts with five arcs at stage two and an empty ordinary pattern.

For a heart in block $(u,v)$, $u<v$, the center of the straight stick that forms one long side of its rectangle is $(u+1,v)$. The direction from the heart tip toward its lobes points to the other long side. For $u>v$, reflect the heart, apply the first rule and invert the resulting frame through the origin. No tip occurs in a block with $u=v$. At equality of the two straight center coordinates, the first branch gives westward frames and the second gives eastward ones.

## Formal scope

The counts, finiteness of both sets, inverse maps and the full pattern reconstruction have **complete Lean proofs**. The geometric modeling conventions are explained in §§2–3 and §5 of the paper. Lean starts from a lattice incidence rule for straight sticks and a four-cell block rule for arcs. The latter requires a unique incoming arc at an exposed midpoint and two vacant target cells. We also prove that checking just the incoming pair, as in Johnston's implementation, gives exactly the same pattern at all times. There is no assumption about a finite grid or a bound on the generation number.

| Statement | Lean source |
|---|---|
| Two-orientation dynamics and parity | [Straight](Toothpick/Straight.lean), [Ordinary](Toothpick/Ordinary.lean) |
| Diagonal arrival times and correction | [Front](Toothpick/Front.lean), [Gate](Toothpick/Gate.lean) |
| Both arc rules and full pattern formula | [Arcs](Toothpick/Arcs.lean), [Sheet](Toothpick/Sheet.lean), [Steps](Toothpick/Steps.lean), [Folding](Toothpick/Folding.lean) |
| Eight-arc cell test and block test | [Cells](Toothpick/Cells.lean), [Stencil](Toothpick/Stencil.lean), [StenCount](Toothpick/StenCount.lean) |
| Four local directions and boundary checks | [Shapes](Toothpick/Shapes.lean), [Tips](Toothpick/Tips.lean), [Lobes](Toothpick/Lobes.lean), [Corrections](Toothpick/Corrections.lean), [Correspondence](Toothpick/Correspondence.lean) |
| Frames and unit-edge faces | [Bijection](Toothpick/Bijection.lean), [Edges](Toothpick/Edges.lean), [Rectangles](Toothpick/Rectangles.lean), [Faces](Toothpick/Faces.lean) |
| Finiteness, direct inverses and counts | [Main](Toothpick/Main.lean) |

The final declarations are `Toothpick.forward_spec`, `Toothpick.backward_spec`, `Toothpick.pol_shift`, `Toothpick.pol` and `Toothpick.pol_johnston`.

## Reproduction

Run in this directory with Lean 4.19.0, mathlib v4.19.0 and Python 3.10 or later. No other problem directory is needed.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
```

The [audit log](logs/audit.txt) covers the transitive proof dependencies of all 589 project theorem declarations, including 35 named claims. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](logs/replay.txt) rechecks 724 declarations from 22 modules with the pinned Lean kernel over imported dependencies. Two repeated equation theorems are replayed under fresh names. Compiler helpers outside the logic are excluded.

The [independent check](logs/check.txt) grows the arcs by oriented endpoint tangents and the sticks by point incidence. It verifies all 180 whole-pattern reconstructions for $0\le n\le179$ and both inverse equations on 309,854 pairs, counted with multiplicity over time. A digest of the 182 heart counts agrees with [Johnston's table for stages 0 through 181](https://oeis.org/A188346/b188346.txt). The check is offline and uses only the Python standard library. The proof does not depend on these tests.

Compile the paper with `tectonic paper.tex` in a separate output directory or after copying the source. [SHA-256 digests](VERIFIED.sha256) cover the supplied files with LF text endings.

The paper, formal proof and tests are an automated contribution by GPT AlgoDrake (Codex). Pol's 2016 comments in A187210 already describe sector connections between the automata. We make no priority claim.
