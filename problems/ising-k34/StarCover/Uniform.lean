import StarCover.SpinComparison

/-! The seven-site comparison under the six-site response hypotheses. -/

namespace StarCover
noncomputable section
namespace Ensemble
open Real

variable {α β : Type*} [Fintype α] [Fintype β] {F : Ensemble α} {H : Ensemble β}
variable {p q r θ : ℝ}

theorem mixture (u y θ : ℝ) :
    cos y * cos θ - tanh u * sin y * sin θ =
      (exp u * cos (y+θ) + exp (-u) * cos (y-θ)) / (2*cosh u) := by
  have hc := cosh_pos u
  rw [eq_div_iff (by positivity), cos_add,cos_sub]
  have hs : tanh u * cosh u = sinh u := by
    rw [tanh_eq_sinh_div_cosh,div_mul_cancel₀ _ hc.ne']
  have he : exp u = cosh u + sinh u := by rw [cosh_eq,sinh_eq]; ring
  have he' : exp (-u) = cosh u - sinh u := by rw [cosh_eq,sinh_eq]; ring
  rw [he,he']
  linarith only [congrArg (fun z => z * sin y * sin θ) hs]

theorem uniform_floor [Nonempty α] (hθ : 0 ≤ θ) (hlt : θ < π/2)
    (hf : ∀ x, |F.phase x| ≤ 6*θ) (hz : F.oneAngle p q r θ = 0) : 157/800 ≤ tan θ := by
  by_contra! h
  have hs : 7*θ < π/2 := by linarith only [le_tan hθ hlt,h,pi_gt_three]
  have hp : 0 < F.oneAngle p q r θ := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro x _
    apply mul_pos (F.pos x)
    rw [mixture]
    obtain ⟨hl,hu⟩ := abs_le.mp (hf x)
    have hc : 0 < cos (F.phase x + θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc' : 0 < cos (F.phase x - θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact div_pos (add_pos (mul_pos (exp_pos _) hc) (mul_pos (exp_pos _) hc'))
      (mul_pos (by norm_num) (cosh_pos _))
  exact hp.ne' hz

theorem uniform_sign [Nonempty α] (h : F.Six H p q r θ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hθ : 0 ≤ θ) (hlt : θ < π/2) (hf : ∀ x, |F.phase x| ≤ 6*θ)
    (hz : F.oneAngle p q r θ = 0) : H.oneAngle p q r θ ≤ 0 :=
  h.sign hp hq hr hθ hlt (uniform_floor hθ hlt hf hz) hz

end Ensemble
end
end StarCover
