import NextMoment.Jet

/-! Convolution over all choices of the slots sent to the first factor. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

def conv (f g : Finset A → ℝ) (T : Finset A) :=
  ∑ S ∈ T.powerset, f S * g (T \ S)

def shift (i : A) (f : Finset A → ℝ) := fun T => f (insert i T)

variable (f g h : Finset A → ℝ) {i : A} {T : Finset A}

@[simp] theorem conv_empty : conv f g ∅ = f ∅ * g ∅ := by simp [conv]

theorem conv_insert (hi : i ∉ T) :
    conv f g (insert i T) = conv (shift i f) g T + conv f (shift i g) T := by
  unfold conv shift
  rw [sum_powerset_insert hi,add_comm]
  congr 1
  · apply sum_congr rfl
    intro S _
    have he : insert i T \ insert i S = T \ S := by
      ext t
      by_cases e : t = i
      · simp [e,hi]
      · simp [e]
    rw [he]
  · apply sum_congr rfl
    intro S hs
    have he : insert i T \ S = insert i (T \ S) := by
      ext t
      by_cases e : t = i
      · simp [e,not_mem_mono (mem_powerset.mp hs) hi]
      · simp [e]
    rw [he]

theorem conv_comm : conv f g = conv g f := by
  funext T
  induction T using Finset.induction_on generalizing f g with
  | empty => simp [mul_comm]
  | insert i T hi ih => rw [conv_insert f g hi,conv_insert g f hi,ih,ih f,add_comm]

theorem conv_sub (T : Finset A) : conv (f-g) h T = conv f h T - conv g h T := by
  simp only [conv,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem conv_shift_left (hi : i ∉ T) :
    conv (shift i (conv f g)) h T =
      conv (conv (shift i f) g) h T + conv (conv f (shift i g)) h T := by
  rw [conv,conv,conv,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  rw [shift,conv_insert _ _ (not_mem_mono (mem_powerset.mp hs) hi),add_mul]

theorem conv_assoc : conv (conv f g) h = conv f (conv g h) := by
  funext T
  induction T using Finset.induction_on generalizing f g h with
  | empty => simp [mul_assoc]
  | insert i T hi ih =>
    rw [conv_insert _ _ hi,conv_insert f _ hi,conv_shift_left _ _ _ hi,
      conv_comm f (shift i (conv g h)),conv_shift_left _ _ _ hi,
      conv_comm (conv (shift i g) h) f,conv_comm (conv g (shift i h)) f,
      ih,ih,ih,add_assoc]

theorem jet_mul (P Q : MvPolynomial V ℝ) : jet l (P*Q) = conv (jet l P) (jet l Q) := by
  funext T
  induction T using Finset.induction_on generalizing P Q with
  | empty => simp
  | insert i T hi ih =>
    rw [jet_insert _ _ hi,pderiv_mul,jet_add,ih,ih,conv_insert _ _ hi]
    congr 1
    · apply sum_congr rfl
      intro S hs
      rw [shift,jet_insert l P (not_mem_mono (mem_powerset.mp hs) hi)]
    · apply sum_congr rfl
      intro S _
      rw [shift,jet_insert l Q (not_mem_mono sdiff_subset hi)]

end
end NextMoment
