import NextMoment.Setting

/-! An explicit error estimate for the ratio in the two-sheet construction. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

variable {s : Shape} {β : ℝ}
namespace Setting
variable (p : s.Setting β)

theorem one_term {v : s.Node} (hv : v ∈ s.core.erase s.root) :
    (1-s.net.vertex p.data univ v) * 2 ^ s.net.adjusted s.core v ≤ 24*(1-p.t) := by
  obtain ⟨hne,hi⟩ := mem_erase.mp hv
  have hh := s.first.min s.card_core
  have he : s.net.adjusted s.core v = (s.net.star s.core v).card := by
    change v ≠ s.net.a at hne
    simp [adjusted,hne]
  have hl := adjusted_min s.failed hh hi
  have hu := adjusted_max s.failed hh hi rfl
  have h2 : (s.net.star s.core v).card = 2 ∨ (s.net.star s.core v).card = 3 := by omega
  rw [p.other hv,he]
  have lt := p.lt
  have hp := p.pos
  rcases h2 with h|h <;> rw [h]
  · nlinarith [sq_nonneg (1-p.t)]
  · nlinarith [mul_nonneg (sq_nonneg (1-p.t)) (show 0 ≤ p.t + 2 by linarith)]

theorem price_bound :
    s.price p.data ≤ 4 * (1-β) * s.kappa + 24*s.d*(1-p.t) := by
  have h := sum_le_sum (s := s.core.erase s.root) (fun v hv => p.one_term hv)
  rw [sum_const,nsmul_eq_mul] at h
  have hc : ((s.core.erase s.root).card : ℝ) ≤ s.d := by
    exact_mod_cast (card_le_card (erase_subset s.root s.core)).trans s.card_core.le
  have he : s.net.adjusted s.core s.root = s.kappa + 1 := by
    rw [adjusted,s.root_count,if_pos (show s.root = s.net.a from rfl)]
  have he' : (2:ℝ)^(s.kappa+1) = 4 * s.kappa := by
    rcases s.kappa_cases with h|h <;> rw [h] <;> norm_num
  rw [price,← sum_erase_add _ _ s.root_mem,p.at_root,he,he']
  linarith only [h,mul_le_mul_of_nonneg_right hc (sub_pos.mpr p.lt).le]

theorem ratio_le :
    s.delta p.data (s.d+1) ≤
      ((s.kappa:ℝ) * ((1-β)/2) + (3*s.d + 1/β) * (1-p.t)) * s.delta p.data s.d := by
  have hp : 0 < s.delta p.data s.d := sub_pos.mpr (s.first.strict p.data).1
  rw [delta_next]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hx : 0 ≤ (1-p.t) / β := (div_pos (sub_pos.mpr p.lt) p.beta).le
  have he : (1/β)*(1-p.t) = (1-p.t)/β := by ring
  linarith only [p.small_edge,p.price_bound,hx,he]

end Setting

end Shape
end
end NextMoment
