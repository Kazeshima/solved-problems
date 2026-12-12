import NextMoment.Gas

/-! The physical subset sum and its response to a single activity. -/

namespace NextMoment
noncomputable section
namespace Gas
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {S A V : Type*} [DecidableEq S] [DecidableEq A] [DecidableEq V]
  (M : Gas S) (b : S → ℝ)

variable (c : S → V)

def part (H : Finset S) : MvPolynomial V ℝ :=
  ∑ T ∈ H.powerset, C (M.weight b T) * ∏ p ∈ T, X (c p)

theorem part_insert {p : S} {H : Finset S} (hp : p ∉ H) :
    M.part b c (insert p H) =
      M.part b c H + C (b p) * X (c p) * M.part (M.pin b p) c H := by
  rw [part,sum_powerset_insert hp,part,part,mul_sum]
  congr 1
  apply sum_congr rfl
  intro T hT
  have hn := not_mem_mono (mem_powerset.mp hT) hp
  rw [weight_insert _ _ hn,prod_insert hn,map_mul]
  ring

theorem part_pin_insert {p : S} {H : Finset S} (hp : p ∉ H) :
    M.part (M.pin b p) c (insert p H) = M.part (M.pin b p) c H := by
  rw [part_insert _ _ _ hp]
  simp [pin]

@[simp] theorem part_empty : M.part b c ∅ = 1 := by simp [part,weight]

theorem constant_part (H : Finset S) : constantCoeff (M.part b c H) = 1 := by
  induction H using Finset.induction_on with
  | empty => simp
  | insert p H hp ih => simp [part_insert _ _ _ hp,ih]

theorem mixed_pins (p q : S) (H : Finset S) :
    C (b p) * X (c p) * (C (M.pin b p q) * M.part (M.pin (M.pin b p) q) c H) =
    C (b q) * (C (M.pin b q p) * X (c p) * M.part (M.pin (M.pin b q) p) c H) := by
  rw [M.pin_pin]
  unfold pin
  rw [M.link_symm p q,map_mul,map_mul]
  ring

theorem part_deriv (v : V) (H : Finset S) :
    pderiv v (M.part b c H) =
      ∑ p ∈ H, if c p = v then C (b p) * M.part (M.pin b p) c H else 0 := by
  induction H using Finset.induction_on generalizing b with
  | empty => simp [pderiv_one]
  | insert p H hp ih =>
    rw [M.part_insert b c hp,map_add,pderiv_mul,pderiv_C_mul,ih,ih,
      sum_insert hp,M.part_pin_insert b c hp,mul_sum,add_comm,add_assoc]
    have eq : C (b p) * pderiv v (X (c p)) * M.part (M.pin b p) c H =
        if c p = v then C (b p) * M.part (M.pin b p) c H else 0 := by
      by_cases h : c p = v
      · simp [h]
      · simp [h,pderiv_X_of_ne]
    rw [eq,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro q _
    split
    · rw [M.mixed_pins b c p q,M.part_insert (M.pin b q) c hp,mul_add,add_comm]
    · simp

end Gas
end
end NextMoment
