import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {d n : ℕ}

theorem row_mass {X : Operator n} (h : X ∈ Matrix.unitaryGroup (Fin n) ℂ) (a) :
    ∑ b, X a b * conj (X a b) = 1 := by
  have e := congrArg (fun M : Operator n => M a a) (Matrix.mem_unitaryGroup_iff.mp h)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.star_def] using e

theorem positive (hn : 0 < n) (h : Achieves n d) : 0 < d := by
  obtain ⟨U,hu,_⟩ := h
  have hp : (0:ℕ) < n * (n+1) := by positivity
  rw [← Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)] at hp
  let i : Fin (target n) := ⟨0, by unfold target; omega⟩
  let a : Fin n := ⟨0,hn⟩
  have he := row_mass (hu i).1 a
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (he.symm ▸ (one_ne_zero : (1:ℂ) ≠ 0))
  apply lt_of_lt_of_le _ ((hu i).2.2 a)
  rw [width_card, card_pos]
  exact ⟨b,mem_filter.mpr ⟨mem_univ _, fun e => hb (by simp [e])⟩⟩

theorem mono_cell {X : Operator n} (hu : X ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hs : Sparse 1 X) (a b) :
    X a b * conj (X a b) = if X a b ≠ 0 then 1 else 0 := by
  by_cases hb : X a b ≠ 0
  · rw [if_pos hb, ← row_mass hu a, sum_eq_single b]
    · intro c _ h
      by_cases hc : X a c ≠ 0
      · have hk := hs a
        rw [width_card,card_le_one] at hk
        exact (h (hk c (mem_filter.mpr ⟨mem_univ _,hc⟩) b (mem_filter.mpr ⟨mem_univ _,hb⟩))).elim
      simp [not_ne_iff.mp hc]
    simp
  simp [not_ne_iff.mp hb]

theorem odd_lower (hn : 1 < n) (ho : n%2=1) (h : Achieves n d) : 2 ≤ d := by
  by_contra hd
  obtain ⟨U,hu,hm⟩ := h.mono (show d ≤ 1 by omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,hn⟩
  have hab : a ≠ b := by simp [a,b]
  have he := (implements_iff _ _).mp hm a b a b
  let m := (univ.filter fun i => U i a b ≠ 0).card
  have hw : (∑ i, U i a b * conj (U i a b)) = (m:ℂ) := by
    simp_rw [fun i => mono_cell (hu i).1 (hu i).2.2 a b]
    rw [← sum_filter]
    simp [m]
  simp only [amplitude,mul_assoc,← mul_sum,hw,pair_self,pick_no hab,add_zero,mul_one] at he
  have h2 : (2:ℂ) * (target n : ℂ) = n*((n:ℂ)+1) := by
    exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have ht : (target n : ℂ) ≠ 0 := by
    have hp : (0:ℕ) < n * (n+1) := by positivity
    rw [← Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)] at hp
    exact_mod_cast (show target n ≠ 0 by unfold target; omega)
  have hv : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  field_simp at he
  have he' : (2:ℂ) * m = n := by
    apply mul_right_cancel₀ hv
    linear_combination 2 * he + h2
  have : 2*m = n := by exact_mod_cast he'
  omega

end SparseWH
