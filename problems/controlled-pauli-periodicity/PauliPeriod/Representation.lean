import PauliPeriod.Pauli
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The faithful unitary matrix representation. -/

namespace PauliPeriod

noncomputable section

open Complex Matrix

def phase (a : Phase) := I^a.val

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (a b : Phase) : phase (a+b) = phase a * phase b := by
  simp only [phase,ZMod.val_add,← I_pow_eq_pow_mod, pow_add]

theorem phase_ne (a : Phase) : phase a ≠ 0 := pow_ne_zero _ I_ne_zero

theorem phase_star (a : Phase) : star (phase a) = phase (-a) := by
  apply mul_right_cancel₀ (phase_ne a)
  rw [← phase_add,neg_add_cancel,phase_zero,phase,star_def,map_pow,conj_I,
    ← mul_pow,neg_mul,I_mul_I,neg_neg,one_pow]

theorem phase_inj : Function.Injective phase := by
  intro a b h
  apply ZMod.val_injective 4
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  unfold phase at h
  generalize a.val = x at *
  generalize b.val = y at *
  interval_cases x <;> interval_cases y <;> norm_num [Complex.ext_iff] at h ⊢

abbrev Unitary (V : Type) [Fintype V] [DecidableEq V] := Matrix.unitaryGroup V ℂ

variable {V : Type} [Fintype V] [DecidableEq V]

def Mon.mat (a : Mon V) : Matrix V V ℂ :=
  Matrix.of (fun i j => if i = a.p j then phase (a.s j) else 0)

omit [Fintype V] in
theorem Mon.entry (a : Mon V) (i j : V) :
    a.mat i j = if i = a.p j then phase (a.s j) else 0 := rfl

omit [Fintype V] in
theorem Mon.one_mat : (1 : Mon V).mat = 1 := by
  ext i j : 1
  simp [entry, Matrix.one_apply]

theorem Mon.mul_mat (a b : Mon V) : (a*b).mat = a.mat*b.mat := by
  ext i j : 1
  simp [Matrix.mul_apply, entry, mul_ite, ite_mul, phase_add]

omit [Fintype V] in
theorem Mon.inv_mat (a : Mon V) : a⁻¹.mat = star a.mat := by
  ext i j : 1
  simp only [entry, Mon.inv_p, Mon.inv_s, Matrix.star_apply, apply_ite (star : ℂ → ℂ),
    phase_star, star_zero]
  by_cases h : j = a.p i
  · subst j
    simp
  · have l : i ≠ a.p⁻¹ j := fun e => h (by rw [e, Equiv.Perm.apply_inv_self])
    simp only [h,l,↓reduceIte]

theorem Mon.unitary (a : Mon V) : a.mat ∈ Unitary V := by
  rw [Matrix.mem_unitaryGroup_iff, ← inv_mat, ← mul_mat,mul_inv_cancel,one_mat]

def reprMon : Mon V →* Unitary V where
  toFun a := ⟨a.mat,a.unitary⟩
  map_one' := Subtype.ext Mon.one_mat
  map_mul' a b := Subtype.ext (Mon.mul_mat a b)

theorem reprMon_val (a : Mon V) : (reprMon a).val = a.mat := rfl

theorem reprMon_injective : Function.Injective (reprMon (V := V)) := by
  intro a b h
  have e (x : V) : a.mat (a.p x) x = b.mat (a.p x) x :=
    congrArg (fun u : Unitary V => u.val (a.p x) x) h
  simp only [Mon.entry,↓reduceIte] at e
  have v (x : V) : a.p x = b.p x := by
    by_contra l
    exact phase_ne _ ((e x).trans (if_neg l))
  refine Mon.ext (Equiv.ext v) (funext fun x => phase_inj ?_)
  simpa only [v,↓reduceIte] using e x

variable (V) [AddCommGroup V]

def Paulis : Subgroup (Unitary V) := (pauli V).map reprMon

variable {V}

theorem stage_unitary {k : ℕ} {a : Mon V} :
    Stage (Paulis _) k (reprMon a) ↔ Stage (pauli _) k a :=
  stage_map reprMon reprMon_injective rfl

theorem level_unitary {k : ℕ} {a : Mon V} :
    Level (Paulis _) k (reprMon a) ↔ Level (pauli _) k a :=
  and_congr_right (fun _ => stage_unitary)

theorem exact_unitary {k : ℕ} {a : Mon V} :
    ExactLevel (Paulis _) k (reprMon a) ↔ ExactLevel (pauli _) k a :=
  and_congr level_unitary (not_congr level_unitary)

theorem period_unitary {m : ℕ} {a : Mon V} :
    Period (Paulis _) m (reprMon a) ↔ Period (pauli _) m a := by
  have t (r : ℕ) : (reprMon a)^r ∈ Paulis V ↔ a^r ∈ pauli V := by
    rw [← map_pow]
    exact stage_unitary (k := 0)
  simp only [Period,t]

end
end PauliPeriod
