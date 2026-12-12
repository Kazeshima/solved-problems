import SparseWH.Balance

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Hollow

variable {V : Type} [Fintype V] {M : Mat V}

namespace Model

variable (h : Model M)

include h

variable [LinearOrder V]

theorem total_even {S : Finset V} (hs : Closed M S)
    (hd : ∀ x ∈ S, (N M x).card ≠ 2) : S.card % 2 = 0 := by
  let f : V → V → ℕ := fun x y => if y ∈ N M x ∧ x < y then 1 else 0
  have row (x : V) (hx : x ∈ S) :
      (N M x).card = ∑ y ∈ S, (f x y + f y x) := by
    have orient (y : V) : f x y + f y x = if y ∈ N M x then 1 else 0 := by
      by_cases hy : y ∈ N M x
      · rcases lt_or_gt_of_ne (h.ne hy) with hlt | hgt
        · simp only [f,hy,h.flip hy,hlt,not_lt_of_ge hlt.le]
          simp
        simp only [f,hy,h.flip hy,hgt,not_lt_of_ge hgt.le]
        simp
      have hyx : x ∉ N M y := fun e => hy (h.flip e)
      simp only [f,hy,hyx]
      simp
    have eq : S.filter (fun y => y ∈ N M x) = N M x := by
      ext y
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun he => hs x hx he
    simp_rw [orient]
    rw [← sum_filter,eq]
    simp
  have split (x : V) (hx : x ∈ S) :
      (N M x).card = 1 + 2 * ((N M x).card/2) := by
    have := h.bound x
    have := h.pos x
    have := hd x hx
    omega
  have e := (sum_congr rfl split).symm.trans (sum_congr rfl row)
  simp_rw [sum_add_distrib,← mul_sum] at e
  rw [sum_comm (f := fun x y => f y x),sum_const,smul_eq_mul,mul_one] at e
  omega

theorem closed_even (S : Finset V) (hs : Closed M S) : S.card%2 = 0 := by
  by_cases hd : ∀ x ∈ S, (N M x).card ≠ 2
  · exact h.total_even hs hd
  push_neg at hd
  obtain ⟨x,hx,he⟩ := hd
  obtain ⟨T,ht,hl,hmod⟩ := h.smaller hs hx he
  exact hmod.trans (closed_even T ht)
termination_by S.card

theorem even : Fintype.card V % 2 = 0 := by
  simpa using h.closed_even univ (fun _ _ => subset_univ _)

end Model

end Hollow

end SparseWH
