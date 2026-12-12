import WernerHolevo.Character

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

variable {r : ℕ} {x : ℕ → ℝ}

def kernel (x : ℕ → ℝ) (i : Half r) (j : D r) :=
  read x (K r i.val (radius j).val)

def warped (x : ℕ → ℝ) (i j : Half r) := read x (H r i.val j.val)

def chirp (x : ℕ → ℝ) (i : Half r) (s : D r) :=
  if i.val=r then phaseFn r x s else 1

theorem Root.chirp_add (h : Root r x) (hr : 0 < r) (i : Half r) (a b : D r) :
    chirp x i (a+b) = chirp x i a * chirp x i b := by
  by_cases e : i.val=r <;> simp [chirp,e,h.add hr]

theorem Root.chirp_unit (h : Root r x) (hr : 0 < r) (i : Half r) (a : D r) :
    UnitPhase (chirp x i a) := by
  by_cases e : i.val=r
  · rw [chirp,if_pos e]
    exact h.unit hr _
  simp [chirp,e,UnitPhase]

theorem Root.warp (h : Root r x) (i j : Half r) :
    warped x i j = read x (K r i.val j.val) * chirp x i ((j.val : D r)^2) := by
  by_cases hi : i.val=r
  · by_cases hj : j.val=0
    · simp [warped,chirp,hi,hj,H,h.zero]
    have ht := h.parts.1.1.1.2
    unfold twists at ht
    have hl := j.isLt
    unfold m at hl
    have e := product_eq h.1 (seq_true ht (j.val-1) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at e
    unfold warped chirp
    rw [if_pos hi,hi,phaseFn,pow_two,← Nat.cast_mul,ZMod.val_natCast]
    exact e.symm
  simp [warped,chirp,H,hi]

theorem Root.warp_eq (h : Root r x) (i : Half r) (a : D r) :
    warped x i (radius a) = kernel x i a * chirp x i (a^2) := by
  rw [h.warp,square_radius]
  rfl

theorem Root.column (h : Root r x) (j : Half r) :
    weight j.val * ∑ i : Half r, warped x i j * conj (warped x i j) = 1 := by
  have ht := h.parts.1.2
  unfold norm at ht
  exact diagonal_eq h.1 (seq_true ht j.val j.isLt _ List.mem_cons_self)

theorem Root.cross (h : Root r x) (j k : Half r) (hjk : j < k) :
    ∑ i : Half r, warped x i j * conj (warped x i k) = 0 := by
  have ht := h.parts.2
  unfold orth at ht
  have hu := seq_true (seq_true ht j.val j.isLt) k.val k.isLt
  rw [if_pos (show j.val < k.val from hjk)] at hu
  exact cross_eq hu

theorem Root.distinct (h : Root r x) (j k : Half r) (hne : j ≠ k) :
    ∑ i : Half r, warped x i j * conj (warped x i k) = 0 := by
  rcases lt_or_gt_of_ne hne with e|e
  · exact h.cross j k e
  have hz := congrArg (conj : ℂ → ℂ) (h.cross k j e)
  simpa only [map_sum,map_mul,starRingEnd_self_apply,mul_comm,map_zero] using hz

theorem Root.norm (h : Root r x) (i : Half r) :
    ∑ j : Half r, weight j.val * (warped x i j * conj (warped x i j)) = 1 := by
  let L : Matrix (Half r) (Half r) ℂ :=
    Matrix.of fun j i => weight j.val * conj (warped x i j)
  let R : Matrix (Half r) (Half r) ℂ := Matrix.of (warped x)
  have he : L * R = 1 := by
    ext a b
    change (∑ i, weight a.val * conj (warped x i a) * warped x i b) = _
    simp_rw [mul_assoc, ← mul_sum]
    rw [Matrix.one_apply]
    by_cases hab : a=b
    · subst b
      rw [if_pos rfl]
      simpa only [mul_comm] using h.column a
    rw [if_neg hab]
    simp_rw [mul_comm (conj _) (warped _ _ _),h.distinct b a (Ne.symm hab),mul_zero]
  have hv := congrArg (fun M : Matrix (Half r) (Half r) ℂ => M i i)
    (Matrix.mul_eq_one_comm.mp he)
  simp only [Matrix.mul_apply,Matrix.one_apply,L,R,Matrix.of_apply,↓reduceIte] at hv
  rw [← hv]
  exact sum_congr rfl fun j _ => by ring

end Small

end WernerHolevo
