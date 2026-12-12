import SingularTrace.Terms

/-! # From integer grids to unitary-weighted trace words -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace

abbrev Route := Term → ℕ
abbrev Relation := ℤ × Letter × Shift × Shift

def put (h : Route) (z : ℤ) (w : Term) : Tally :=
  if z = 0 then .empty else .one 15 (w.move (h w)).code z

/-- Left and right exponents, shifted by one. The final six coordinates
of the 36-coordinate Gram checker have coefficient zero. -/
def lefte (i : ℕ) := if i/6 = 1 then 2 else if i/6 = 4 then 0 else 1
def righte (i : ℕ) := if i/6 = 2 then 2 else if i/6 = 3 then 0 else 1

theorem leb (i : ℕ) : lefte i ≤ 2 := by unfold lefte; split_ifs <;> decide
theorem reb (i : ℕ) : righte i ≤ 2 := by unfold righte; split_ifs <;> decide

def atom (a : Letter) (i j : ℕ) : Term :=
  ⟨a, digit i, digit j, ⟨3 - righte i, by omega⟩,
    ⟨(2 - lefte i) + lefte j, by have := leb j; omega⟩, ⟨1 + righte j, by have := reb j; omega⟩⟩

def gridTerms (h : Route) (q : Grid) (a : Letter) : Tally :=
  Tally.collect coords (fun i =>
    Tally.collect coords (fun j => put h (q i j) (atom a i j)))

def cancel (h : Route) (t : Relation) : Tally :=
  let (k,b,r,s) := t
  .add (put h (4 * k) ⟨3,0,b,2,r,s⟩)
    (.add (put h (-k) ⟨3,1,b,2,r,s⟩)
      (.add (put h (-k) ⟨3,2,b,2,r,s⟩) (put h k ⟨3,3,b,2,r,s⟩)))

def target (h : Route) (k : ℤ) : Tally :=
  .add (put h (99*k) ⟨0,0,0,2,2,2⟩)
    (.add (put h (102*k) ⟨0,1,1,2,2,2⟩)
      (.add (put h (24*k) ⟨0,1,2,2,2,2⟩)
        (.add (put h (-75*k) ⟨0,0,0,2,2,3⟩)
          (put h (-150*k) ⟨0,1,1,2,2,3⟩))))

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def price (W : Uni ι) (u : Six ι) (i : ℕ) := sym W u (Term.decode i)
def entry (W : Uni ι) (u : Six ι) (i : ℕ) :=
  pw W ((lefte i : ℤ) - 1) * u.get (digit i) * pw W ((righte i : ℤ) - 1)
def block (W : Uni ι) (u : Six ι) (q : Grid) (D : Mat ι) :=
  form q (fun i j => pair D (entry W u i) (entry W u j))

variable (W : Uni ι)

theorem put_eval {u : Six ι} (hu : u.Herm) (h : Route) (z : ℤ) (w : Term) :
    (put h z w).eval (price W u) = z * sym W u w := by
  have b (v : Term) : v.code < 2 ^ 15 := by
    unfold Term.code Word.push Term.pack
    omega
  unfold put
  split
  · subst z; simp [Tally.eval]
  · rw [Tally.eval_one _ _ _ _ (b _)]
    unfold price
    rw [sym_move W hu]

private theorem atom_value {u : Six ι} (hu : u.Herm) (a : Letter) (i j : ℕ) :
    value W u (atom a i j) = pair (u.get a) (entry W u i) (entry W u j) := by
  have hr : val (atom a i j).r = -((righte i : ℤ) - 1) := by
    simp only [atom,val]
    have := reb i
    omega
  have hs : val (atom a i j).s = -((lefte i : ℤ) - 1) + ((lefte j : ℤ) - 1) := by
    simp only [atom,val]
    have := leb i
    omega
  have ht : val (atom a i j).t = ((righte j : ℤ) - 1) := by
    simp only [atom,val]
    omega
  rw [value, hr, hs, ht, pw_add W (-_), pw_neg, pw_neg]
  simp only [atom, pair, entry, conjTranspose_mul, (hu _).eq, mul_assoc]

theorem grid_eval {u : Six ι} (hu : u.Herm) (h : Route) (q : Grid) (a : Letter) :
    (gridTerms h q a).eval (price W u) = Six.orbit (fun v => block W v q (v.get a)) u := by
  simp only [gridTerms, Tally.eval_collect, put_eval W hu]
  change form q (fun i j => sym W u (atom a i j)) = _
  simp only [sym, Six.orbit, atom_value W hu, atom_value W hu.next, atom_value W hu.next.next,
    atom_value W hu.flip, atom_value W hu.flip.next, atom_value W hu.flip.next.next, form_add, block]

end
end SingularTrace
