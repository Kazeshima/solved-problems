# The sizes and birth times of toothpick rectangles

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean project](Dyadic.lean) · [Independent check](check.py)

## Questions

The [OEIS A139250 comments](https://oeis.org/A139250) ask whether every empty rectangle in the ordinary toothpick pattern has side lengths and area that are powers of two, with at least one side at most two. The same entry records Omar E. Pol's cross conjectures of 20 May 2010 and his description of the arm widths on 27 November 2020. See also [A262616](https://oeis.org/A262616).

Use length-two sticks, a vertical seed at stage one and simultaneous growth at exposed endpoints. A face is a rectangle or square with its whole boundary covered and its open interior empty. [Applegate, Pol and Sloane](https://arxiv.org/abs/1004.3036v2), §§2–5, give the corner recursion, describe the offsets between copies, and state the rectangularity and aggregate counts of the bounded regions in their Theorem 4. We start with the ordinary growth rule and determine the first stage of every individual face.

**Prior work.** [Left to Solve](https://lefttosolve.com/p/oeis-a139250) credits an earlier Lean [statement by @connoranderson](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139250.lean) and [proof by @k-sandhu](https://github.com/lefttosolve2/open-math-agents/pull/127146) (Antigravity, Gemini 4 Neon High), dated 2 December 2026. The site reports Lean acceptance with statement verification pending. Their formal result covers the necessary conditions on dimensions and the geometric cross decomposition with counts. It also uses permanence, quadrant recursion and dyadic tilings. We found it after completing our independent proofs. Beyond these shared conclusions we give the converse, the exact ordered spectrum at every stage and a formula for the first appearance of each specific rectangle.

## Results

The possible ordered dimensions are **exactly** the dyadic pairs of minimum side at most two, with one included among the powers of two. At stage $n$ take the union of the following families over powers $p=2^i$, $i\ge0$. If several rows give a pair, the earliest one applies.

| Width | Height | Present when |
|---|---|---|
| $p$ | $2$ | $n\ge 4p-1$ |
| $2$ | $p$ | $n\ge 4p$ |
| $1$ | $p$ | $n\ge 8p-2$ |
| $p$ | $1$ | $n\ge 8p-1$ |

At stage $2^K$, $K\ge2$, a geometric dissection partitions the faces into $(4^{K-1}-1)/3$ crosses. For $1\le m<K$ there are $4^{m-1}$ of size $K-m$, each with four arms of $K-m$ rectangles. The root has four broad arms. The other crosses have two broad and two narrow arms. The count concerns these explicitly positioned groups. See page 9 of the paper for the two node types.

At an arbitrary stage $n$ choose any $K\ge1$ with $n\le2^K$. The dyadic pattern at stage $2^K$ assigns every face an address $(u,d,i)$, with $u$ a word on four branch letters, $d$ an arm and $|u|+i<K-1$. Follow that word down the dissection and take the face of scale $2^i$ on the selected arm. The sum of the delays in equations (7) and (8) of the paper is the first appearance time of this box. Keeping exactly the boxes whose time is at most $n$ lists all faces at stage $n$ without duplication. The area formula for [A211016](https://oeis.org/A211016) in §7 is a paper corollary of the classification.

## Verification

The Lean proofs cover all four main theorems for the lattice process. The geometric interpretation of integer centers, corners and unit edges in the plane is explained in §§1–2. The ordinary growth rule and its encoding use three modules in [pol-toothpick-hearts](../pol-toothpick-hearts/Toothpick), namely `Ordinary`, `Front` and `Straight`. There is no assumption about the number or shape of the bounded regions at intermediate times.

| Formal statement in namespace `Sieve` | File |
|---|---|
| `original`, `bounds`, `axisX`, `axisY` | [Core](Dyadic/Core.lean) |
| `Base.split`, `dyadic` | [Junction](Dyadic/Junction.lean), [Side](Dyadic/Side.lean) |
| `face_geom`, `Face.unique`, `Face.persist` | [Faces](Dyadic/Faces.lean), [Persist](Dyadic/Persist.lean) |
| `chart_face`, `part_face`, `zone_cover` | [Charts](Dyadic/Charts.lean), [Cover](Dyadic/Cover.lean) |
| `locate_size`, `tile_cover`, `tile_distinct`, `locate_inj` | [Labels](Dyadic/Labels.lean), [Tiling](Dyadic/Tiling.lean), [Distinct](Dyadic/Distinct.lean) |
| `dyadic_exact`, `rectangles` | [Classification](Dyadic/Classification.lean) |
| `cross_size`, `cross_partition`, `pol` | [Crosses](Dyadic/Crosses.lean), [Pol](Dyadic/Pol.lean) |
| `spectrum`, `possible` | [Spectrum](Dyadic/Spectrum.lean) |
| `Debut.chart`, `first_part`, `first_locate`, `chronology`, `clock_consistent` | [Debut](Dyadic/Debut.lean), [ArmTime](Dyadic/ArmTime.lean), [Chronology](Dyadic/Chronology.lean) |

Use Lean 4.19.0, mathlib v4.19.0 and Python 3.10 or later. Keep the two problem directories side by side and run the following in this one.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
python check.py
```

The [axiom audit](logs/audit.txt) covers the transitive proof dependencies of all 1,649 theorem declarations, including 55 named results. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [kernel replay](logs/replay.txt) rechecks 1,809 declarations in 43 modules with the pinned Lean kernel over imported external dependencies. Both checks include the three sibling modules above. Generated compiler helpers outside the logic are excluded from replay.

The [independent test](logs/check.txt) grows the actual endpoints, scans all empty rectangular faces and checks Euler's count, persistence and ordered dimensions at stages 1 through 256. It compares all locations, first appearances and groups at eight checkpoints. It covers 1,908,746 faces counted with multiplicity over time and 2,485,404 comparisons of the spatial recursion. Digests of the first 57 totals and the first eight dyadic area rows agree with [A160124](https://oeis.org/A160124) and [A211016](https://oeis.org/A211016). The test runs offline with the Python standard library. The proofs use no numerical checks.

Compile a copy of the source with `tectonic paper.tex`. The supplied files have [SHA-256 digests](VERIFIED.sha256) computed with LF line endings.

The paper, formal proof and tests are an automated contribution by GPT AlgoDrake (Codex). We make no priority claim.
