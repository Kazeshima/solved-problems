import NextMoment.ErrorBound

/-! Arbitrary proximity with exactly prescribed first moment. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

theorem setting {β ε : ℝ} (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) :
    ∃ p : s.Setting β, (3*s.d + 1/β) * (1-p.t) < ε := by
  let c : ℝ := 3*s.d + 1/β
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨z,hz,hz'⟩ := exists_between
    (lt_min (div_pos (sub_pos.mpr hb') (by norm_num : (0:ℝ) < 2)) (div_pos he hc))
  have hl := hz'.trans_le (min_le_left _ _)
  have he' := hz'.trans_le (min_le_right _ _)
  have h0 : 0 < 1-z := by linarith
  have h1 : 1-z < 1 := by linarith
  have hh : β < (1-z)^s.kappa := by
    rcases s.kappa_cases with h|h <;> rw [h] <;> nlinarith [sq_nonneg z]
  refine ⟨⟨1-z,h0,h1,hb,hh⟩,?_⟩
  change c * (1-(1-z)) < ε
  rw [sub_sub_cancel,mul_comm]
  exact (lt_div_iff₀ hc).mp he'

theorem approach {μ ε : ℝ} (h0 : 0 < μ) (h1 : μ < 1/2) (he : 0 < ε) :
    ∃ P : Parameters s.Node, s.net.q P univ 1 = μ ∧
      s.delta P (s.d+1) / s.delta P s.d < s.kappa * μ + ε := by
  let β := 1 - 2*μ
  have hb : 0 < β := by unfold β; linarith
  have hb' : β < 1 := by unfold β; linarith
  have eq : (1-β) / 2 = μ := by unfold β; ring
  obtain ⟨p,hp⟩ := s.setting hb hb' he
  refine ⟨p.data,p.mean.trans eq,?_⟩
  have ht := p.ratio_le
  rw [eq] at ht
  have hpos : 0 < s.delta p.data s.d := sub_pos.mpr (s.first.strict p.data).1
  apply (div_lt_iff₀ hpos).mpr
  exact ht.trans_lt (mul_lt_mul_of_pos_right (add_lt_add_left hp _) hpos)

end Shape
end
end NextMoment
