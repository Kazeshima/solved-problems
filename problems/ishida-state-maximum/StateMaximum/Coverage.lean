import StateMaximum.CouponMoments

/-! Second-moment proof of the coupon lower tail, independent of
the geometric waiting-time argument in the paper. -/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [Fintype α] (Ω : Finset β) (J : β → ℕ → α)

def incomplete (T : ℕ) := Ω.filter (fun u => 0 < missing (J u) T)

theorem incomplete_le (T : ℕ) : (incomplete Ω J T).card ≤ singleSum Ω J T := by
  have he : (incomplete Ω J T).card = ∑ _u ∈ incomplete Ω J T, 1 := by simp
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset
    (show incomplete Ω J T ⊆ Ω from filter_subset _ _))
  exact sum_le_sum fun _ hu => (mem_filter.mp hu).2

private theorem sq_pair (a : ℕ) : a^2 = a + a*(a-1) := by
  cases a with
  | zero => decide
  | succ a =>
    rw [Nat.succ_sub_one]
    ring

theorem incomplete_cauchy (T : ℕ) :
    (singleSum Ω J T)^2 ≤ (incomplete Ω J T).card * (singleSum Ω J T + pairSum Ω J T) := by
  let f := fun u => missing (J u) T
  have he : ∑ u ∈ incomplete Ω J T, f u = singleSum Ω J T := by
    refine sum_subset (filter_subset _ _) ?_
    intro u hu hn
    exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hu,h⟩)
  have hc := sum_mul_sq_le_sq_mul_sq (incomplete Ω J T) (fun _ => 1) f
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,he] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  refine le_trans (sum_le_sum_of_subset
    (show incomplete Ω J T ⊆ Ω from filter_subset _ _)) ?_
  unfold singleSum pairSum ordered
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => (sq_pair _).le

variable {Ω J} {D h : ℕ}

/-- The two numerators on the right, divided by h^T times the sample
size, approach exp(-C) and exp(-C)+exp(-2C) at T=h(log h+C),
up to rounding. Take either sign of C.
The unsimplified form handles floors and ceilings exactly. -/
theorem coverage_bounds (T : ℕ) (hh : Fintype.card α = h)
    (hu : ∀ t < T, Upper Ω J D t) (hl : ∀ t < T, Lower Ω J h t) :
    h^T * (incomplete Ω J T).card ≤ (h-1)^T * (Ω.card*h) ∧
    h^T * ((D-1)^T * (Ω.card*h))^2 ≤
      (D^T)^2 * (incomplete Ω J T).card *
        ((h-1)^T * (Ω.card*h) + (h-2)^T * (Ω.card*(h*(h-1)))) := by
  obtain ⟨ha,hb,hc⟩ := coupon_moments T hh hu hl
  refine ⟨(Nat.mul_le_mul_left _ (incomplete_le _ _ _)).trans hb,?_⟩
  have hm := Nat.pow_le_pow_left ha 2
  rw [mul_pow (D^T)] at hm
  have he := hm.trans (Nat.mul_le_mul_left _ (incomplete_cauchy Ω J T))
  calc
    _ ≤ h^T * ((D^T)^2 * ((incomplete Ω J T).card *
          (singleSum Ω J T + pairSum Ω J T))) := Nat.mul_le_mul_left _ he
    _ = (D^T)^2 * (incomplete Ω J T).card *
          (h^T * singleSum Ω J T + h^T * pairSum Ω J T) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add hb hc)

end StateMaximum.Allocation
