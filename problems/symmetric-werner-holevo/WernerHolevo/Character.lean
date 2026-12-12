import WernerHolevo.Terms
import WernerHolevo.Radii
import WernerHolevo.Fourier

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

variable {r : ℕ} {x : ℕ → ℝ}

def phaseFn (r : ℕ) (x : ℕ → ℝ) (a : D r) := read x (G r a.val)

theorem Root.zero (h : Root r x) : phaseFn r x 0 = 1 := by
  apply Complex.ext <;> simp [phaseFn,G,read,h.1,h.2.1]

theorem Root.parts (h : Root r x) :
    (((TrueAt x (roots r) ∧ TrueAt x (twists r)) ∧ TrueAt x (auto r)) ∧
      TrueAt x (norm r)) ∧ TrueAt x (orth r) := by
  simpa only [equations,append_true] using h.2.2

theorem Root.next (h : Root r x) (hr : 0 < r) (a : D r) :
    phaseFn r x (a+1) = phaseFn r x a * read x (G r 1) := by
  have he : (a+1).val = (a.val+1) % n r := by
    conv => lhs; rw [← ZMod.natCast_zmod_val a,← Nat.cast_one,← Nat.cast_add,ZMod.val_natCast]
  rw [phaseFn,phaseFn,he]
  have ha := ZMod.val_lt a
  unfold n at ha
  cases hj : a.val with
  | zero =>
    have h₀ : read x (G r 0) = 1 := by
      apply Complex.ext <;> simp [G,read,h.1,h.2.1]
    rw [h₀,one_mul,Nat.mod_eq_of_lt (by unfold n; omega)]
  | succ j =>
    have hr := h.parts.1.1.1.1
    unfold roots at hr
    exact (product_eq h.1 (seq_true hr j (by omega))).symm

theorem Root.pow (h : Root r x) (hr : 0 < r) (k : ℕ) :
    phaseFn r x (k : D r) = read x (G r 1)^k := by
  induction k with
  | zero => rw [Nat.cast_zero,h.zero,pow_zero]
  | succ k ih => rw [Nat.cast_succ,h.next hr,ih,pow_succ]

theorem Root.add (h : Root r x) (hr : 0 < r) (a b : D r) :
    phaseFn r x (a+b) = phaseFn r x a * phaseFn r x b := by
  rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b,
    ← Nat.cast_add,h.pow hr,h.pow hr,h.pow hr,pow_add]

theorem Root.unit (h : Root r x) (hr : 0 < r) (a : D r) : UnitPhase (phaseFn r x a) := by
  have hp := h.pow hr (n r)
  rw [ZMod.natCast_self,h.zero] at hp
  have hk : ‖read x (G r 1)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by unfold n; omega : n r ≠ 0)).mp
    rw [← norm_pow,← hp,norm_one]
  rw [← ZMod.natCast_zmod_val a,h.pow hr,UnitPhase,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_pow,hk]
  simp

end Small

end WernerHolevo
