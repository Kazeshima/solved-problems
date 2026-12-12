# A second enumeration with the affine column fixed

[projection.rs](projection.rs) independently computes the input used by
Sections 2–4 of the [paper](../output/pdf/paper.pdf#page=3). Its inputs
are the three lengths and determinant cutoffs. The affine column stays
fixed throughout. There is no parity split. Each choice of row uses an
orthogonal projection. The inverse at a leaf is computed separately by
fraction-free Gauss–Jordan elimination.

| Qubits $n$ | Cutoff $L_n$ | Leaves in this search | Distinct $(\Delta,Q)$ | Canonical characters with $Q\ge L_n$ |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 17 | 697 | 6 | 8 |
| 8 | 37 | 15,285 | 12 | 91 |
| 9 | 99 | 49,772 | 26 | 167 |

The two searches can have different numbers of leaves because they use
different symmetries and row orders. The entries that must agree are the
sets of determinant-denominator pairs and of canonical angle lists.
[extremes.py](extremes.py) checks both equalities on every full run.

## Normalization

Put $N=n+1$. The search uses $N$-component sign rows with the last
coordinate fixed at $+1$. Each of the other bits of a row mask records
a minus sign. Take any row as origin and flip the corresponding physical
coordinates so the origin becomes all ones. The binary matrix $C$ formed
by the other $n$ masks is square, with $|\det C|=\Delta$.
By Section 2 any two masks in a solution with $\Delta\ge L_n$ have
Hamming distance between $2$ and $N-2$. In particular these are the
possible weights of every nonzero mask.

## Projection and pruning

For the selected rows $R$, let $D=\det(RR^\top)$ and

$$
P=D\big(I-R^\top(RR^\top)^{-1}R\big).
$$

At the first row $D=N$ and $P=NI-J$. The updated Gram determinant for
a proposed sign column $x$ is $E=x^\top P x$. Since $P\mathbf1=0$,
this is four times the sum of the submatrix indexed by its negative
coordinates. Projecting away the residual of $x$ gives the next matrix

$$
P'=\frac{EP-(Px)(Px)^\top}{D}.
$$

The formula follows by subtracting the orthogonal projection onto the
line spanned by $Px$ and then multiplying by $E$. Integrality also follows
from the adjugate formula for $P$. The program checks each division.

With $r$ rows still to choose and $T=(2^n L_n)^2$, a necessary condition
for $x$ to occur anywhere in the solution is $E N^{r-1}\ge T$.
Indeed, one may take this row next and bound the remaining squared
residual lengths by $N$. Choose among the remaining rows of a solution
one maximizing $E$. All $r$ projected rows then have squared norm at most
$E/D$ in the current complement. Hadamard gives the additional condition
$E^r\ge T D^{r-1}$ for that next row. Both tests compare integers.

## Ties and coordinate permutations

Group physical columns with identical entries in the previously chosen
rows. Initially there is a single physical block and a separate affine
column. Within each block, placing the negative signs at the highest
bit indices maximizes the next mask. Write $c(x)$ for the result.
The program tabulates this operation for each set of block boundaries.

At a node consider a completion. Choose its next row by maximizing the
pair $(E,c(x))$ lexicographically. Permuting coordinates within the
blocks realizes its mask as $c(x)$ without changing the previous rows.
These permutations preserve all previously imposed conditions on the
other candidates, since they preserve the entire prefix and hence each
earlier partition. In particular they preserve projected lengths,
canonical masks and distances to earlier rows. Every remaining row
therefore survives the test that its pair be at most the chosen pair.
The new mask splits the old blocks into contiguous subblocks. Induction
shows that some branch represents every completion. Keeping equal pairs
allows ties between distinct rows.

## Leaf arithmetic

The final Gram determinant is checked to be the exact square of
$2^n\Delta$. Integer elimination on $[C\mid I]$ produces a signed
scale $s$, with $|s|=\Delta$, and $Y=s C^{-1}$. The code verifies
$CY=sI$ by multiplication. Thus the least positive inverse denominator
is $Q=\Delta/\gcd(\Delta,Y_{11},\ldots,Y_{nn})$, taking all entries.
This equals (5) in the paper. Indeed the lower block of $2\Delta H^{-1}$
after normalization is $\pm Y$. The remaining entries are signed row or
column sums of this block, with a possible additional $2\Delta$ at the
corner, as follows by block inversion in (4).

Every case with $Q\ge L_n$ has $Q=\Delta$. The program tries subset sums
of columns of $Y$ until it finds $v$ with $\gcd(\Delta,v_1,\ldots,v_n)=1$.
It finds one in every such case. Failure terminates the run. The identity
$CY=sI$ implies $Cv=0\bmod\Delta$, so Section 4 shows that this is a
generator. Finally reduce under multiplication by units, coordinate sign
changes and permutations. Equality of the resulting lists gives a second
check of the finite input to the upper bound.
