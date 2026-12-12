import StarCover.Pinned

/-! The pinned quantities are exactly the response after setting the
angle at the selected mark to zero. -/

namespace StarCover
noncomputable section
namespace Ensemble
open Real

variable {α : Type*} [Fintype α] (F : Ensemble α)

def vanishZ (θ s v w : ℝ) :=
  ∑ x, F.w x * F.factor s x * cos (F.arg v w x - θ * F.i x)

def vanishD (θ s v w : ℝ) :=
  ∑ x, F.w x * F.factor s x * (F.i x * sin (F.arg v w x - θ * F.i x))

def vanish (θ s v w : ℝ) := F.vanishD θ s v w / F.vanishZ θ s v w

theorem vanishZ_eq {θ : ℝ} (ht : 0 ≤ θ) (hlt : θ < π/2) (s v w : ℝ) :
    F.vanishZ θ s v w = cos θ * F.pinZ (tan θ) s v w := by
  have he := arctan_tan (show -(π/2) < θ by linarith [pi_pos]) hlt
  unfold vanishZ pinZ tiltedZ tiltedD
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hc := cos_spin (F.hi x) (tan θ)
  have hs := sin_spin (F.hi x) (tan θ)
  rw [he] at hc hs
  rw [cos_sub,hc,hs]
  ring

theorem vanishD_eq {θ : ℝ} (ht : 0 ≤ θ) (hlt : θ < π/2) (s v w : ℝ) :
    F.vanishD θ s v w = cos θ * (F.tiltedD s v w - tan θ*F.tiltedZ s v w) := by
  have he := arctan_tan (show -(π/2) < θ by linarith [pi_pos]) hlt
  unfold vanishD tiltedD tiltedZ
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hc := cos_spin (F.hi x) (tan θ)
  have hs := sin_spin (F.hi x) (tan θ)
  rw [he] at hc hs
  rw [sin_sub,hc,hs]
  rcases F.hi x with h|h <;> rw [h] <;> ring

theorem vanish_eq {θ : ℝ} (ht : 0 ≤ θ) (hlt : θ < π/2) (s v w : ℝ) :
    F.vanish θ s v w = F.pinM (tan θ) s v w := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hlt⟩
  rw [vanish,F.vanishZ_eq ht hlt,F.vanishD_eq ht hlt,mul_div_mul_left _ _ hc.ne']
  rfl

theorem pin_pos {θ s v w : ℝ} (ht : 0 ≤ θ) (hlt : θ < π/2)
    (hz : 0 < F.vanishZ θ s v w) : 0 < F.pinZ (tan θ) s v w := by
  rw [F.vanishZ_eq ht hlt] at hz
  exact pos_of_mul_pos_right hz (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hlt⟩).le

end Ensemble
end
end StarCover
