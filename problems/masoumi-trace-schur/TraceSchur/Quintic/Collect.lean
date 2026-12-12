import TraceSchur.Quintic.Tally
import TraceSchur.Quintic.Words
import Mathlib.Tactic.LinearCombination

/-! # From integer tables to symmetrised traces -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Quintic

abbrev Hint := Word → ℕ
abbrev ZeroTerm := ℤ × Letter × Letter × Letter

def tick (h : Hint) (z : ℤ) (w : Word) : Tally :=
  if z = 0 then .empty else .one 13 (w.move (h w)).code z

/-- Prefix the weight and reverse the left word for the adjoint. -/
def cell (a : Letter) (i j : ℕ) : Word :=
  ⟨a, digit i, digit (i / 6), digit (j / 6), digit j⟩

def table (h : Hint) (q : Grid) (a : Letter) : Tally :=
  Tally.collect coords (fun i =>
    Tally.collect coords (fun j => tick h (q i j) (cell a i j)))

def relation (h : Hint) (t : ZeroTerm) : Tally :=
  let (k,b,c,d) := t
  .add (tick h (4 * k) ⟨3,0,b,c,d⟩)
    (.add (tick h (-k) ⟨3,1,b,c,d⟩)
      (.add (tick h (-k) ⟨3,2,b,c,d⟩) (tick h k ⟨3,3,b,c,d⟩)))

def goal (h : Hint) (k : ℤ) : Tally :=
  .add (tick h k ⟨0,0,0,0,0⟩)
    (.add (tick h (-k) ⟨0,0,0,0,2⟩)
      (.add (tick h (-k) ⟨0,0,0,1,0⟩) (tick h k ⟨0,0,0,1,2⟩)))

noncomputable section

namespace Six

variable {ι : Type*} [Fintype ι]

def price (u : Six ι) (i : ℕ) := u.sym (Word.decode i)
def monomial (u : Six ι) (i : ℕ) := u.get (digit (i / 6)) * u.get (digit i)
def part (u : Six ι) (q : Grid) (W : Mat ι) :=
  form q (fun i j => pair W (u.monomial i) (u.monomial j))

theorem tick_eval {u : Six ι} (hu : u.Herm) (h : Hint) (z : ℤ) (w : Word) :
    (tick h z w).eval u.price = z * u.sym w := by
  have b (v : Word) : v.code < 2 ^ 13 := by
    unfold Word.code Word.push
    omega
  unfold tick
  split
  · subst z; simp [Tally.eval]
  · rw [Tally.eval_one _ _ _ _ (b _)]
    unfold price
    rw [sym_move hu]

private theorem cell_value {u : Six ι} (hu : u.Herm) (a : Letter) (i j : ℕ) :
    u.value (cell a i j) = pair (u.get a) (u.monomial i) (u.monomial j) := by
  simp only [value, cell, pair, monomial, conjTranspose_mul, (hu _).eq, mul_assoc]

theorem table_eval {u : Six ι} (hu : u.Herm) (h : Hint) (q : Grid) (a : Letter) :
    (table h q a).eval u.price = orbit (fun v => v.part q (v.get a)) u := by
  simp only [table, Tally.eval_collect, tick_eval hu]
  change form q (fun i j => u.sym (cell a i j)) = _
  simp only [sym, orbit, cell_value hu, cell_value hu.next, cell_value hu.next.next,
    cell_value hu.flip, cell_value hu.flip.next, cell_value hu.flip.next.next, form_add, part]

/-- The extra positive weight p, paired with x in a spectral decomposition. -/
def p (u : Six ι) : Mat ι := (4 : ℤ) • u.a - u.b - u.c + u.x

theorem part_p (u : Six ι) (q : Grid) :
    u.part q u.p = 4 * u.part q u.a - u.part q u.b - u.part q u.c + u.part q u.x := by
  have step (X Y : Mat ι) : pair u.p X Y = 4 * pair u.a X Y + (-1) * pair u.b X Y +
      (-1) * pair u.c X Y + pair u.x X Y := by
    simp only [p, pair, tr, add_mul, sub_mul, smul_mul_assoc, trace_smul,
      trace_add, trace_sub, Complex.add_re, Complex.sub_re, Complex.re_zsmul]
    norm_num [zsmul_eq_mul]
    ring
  simp only [part, step, form_add, form_mul]
  ring

def Ortho (u : Six ι) := u.x * u.p = 0

def All (φ : Six ι → Prop) (u : Six ι) : Prop :=
  φ u ∧ φ u.next ∧ φ u.next.next ∧ φ u.flip ∧ φ u.flip.next ∧ φ u.flip.next.next

private theorem relation_value {u : Six ι} (hu : u.Ortho) (b c d : Letter) :
    4 * u.value ⟨3,0,b,c,d⟩ - u.value ⟨3,1,b,c,d⟩ - u.value ⟨3,2,b,c,d⟩ +
      u.value ⟨3,3,b,c,d⟩ = 0 := by
  let Z := u.get b * (u.get c * u.get d)
  have e : tr (u.x * (u.p * Z)) = 0 := by
    rw [← mul_assoc, show u.x * u.p = 0 from hu, zero_mul]
    simp [tr]
  change 4 * tr (u.x * (u.a * Z)) - tr (u.x * (u.b * Z)) - tr (u.x * (u.c * Z)) +
    tr (u.x * (u.x * Z)) = 0
  simp only [p, add_mul, sub_mul, mul_add, mul_sub, tr_add, tr_sub,
    smul_mul_assoc, mul_smul_comm] at e
  have z4 (A : Mat ι) : tr ((4 : ℤ) • A) = 4 * tr A := by
    simp only [tr, trace_smul, Complex.re_zsmul]
    norm_num [zsmul_eq_mul]
  rw [z4] at e
  exact e

theorem relation_eval {u : Six ι} (hu : u.Herm) (ho : All Ortho u) (h : Hint) (t : ZeroTerm) :
    (relation h t).eval u.price = 0 := by
  rcases t with ⟨k,b,c,d⟩
  rcases ho with ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩
  have e : 4 * u.sym ⟨3,0,b,c,d⟩ - u.sym ⟨3,1,b,c,d⟩ - u.sym ⟨3,2,b,c,d⟩ +
      u.sym ⟨3,3,b,c,d⟩ = 0 := by
    unfold sym orbit
    linarith only [relation_value a₁ b c d, relation_value a₂ b c d, relation_value a₃ b c d,
      relation_value a₄ b c d, relation_value a₅ b c d, relation_value a₆ b c d]
  simp only [relation, Tally.eval_add, tick_eval hu, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  linear_combination (k : ℝ) * e

end Six
end
end TraceSchur.Quintic
