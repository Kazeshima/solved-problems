import StarCover.Tilt

/-! Transfer from the actual partition functions to normalized moments. -/

namespace StarCover
noncomputable section
namespace Ensemble
open Real

variable {α β : Type*} [Fintype α] [Fintype β] {F : Ensemble α} {H : Ensemble β}
variable {s v w : ℝ}

theorem tiltedZ_eq (hz : 0 < F.Z) (s v w : ℝ) :
    F.tiltedZ s v w = (norm v w*F.Z) * F.data.weight (constPart s v w)
      (leftPart s v w) (rightPart s v w) (pairPart s v w) := by
  rw [tiltedZ_raw]
  simp only [data,response,View.weight]
  field_simp
  ring

theorem tiltedD_eq (hz : 0 < F.Z) (s v w : ℝ) :
    F.tiltedD s v w = (norm v w*F.Z) * F.data.marked (constPart s v w)
      (leftPart s v w) (rightPart s v w) (pairPart s v w) := by
  rw [tiltedD_raw]
  simp only [data,response,View.marked]
  field_simp
  ring

theorem tilted_eq (hz : 0 < F.Z) (s v w : ℝ) :
    F.tilted s v w = F.data.mag (constPart s v w)
      (leftPart s v w) (rightPart s v w) (pairPart s v w) := by
  rw [tilted,tiltedD_eq hz,tiltedZ_eq hz, mul_div_mul_left _ _ (mul_pos (norm_pos v w) hz).ne']
  rfl

theorem deleted_eq (hz : 0 < F.Z) (s v : ℝ) :
    F.tilted s v v = F.data.deleted s v := by
  rw [tilted_eq hz]
  unfold View.deleted constPart leftPart rightPart pairPart
  rw [show v-s*v = v*(1-s) by ring,show s*v*v = s*v^2 by ring,← sq]

theorem retained_eq (hz : 0 < F.Z) (v : ℝ) :
    F.tilted 0 v v = F.data.retained v := by
  simp [deleted_eq hz,View.deleted, View.retained]

theorem weight_pos (hz : 0 < F.Z) (ht : 0 < F.tiltedZ s v w) :
    0 < F.data.weight (constPart s v w) (leftPart s v w)
      (rightPart s v w) (pairPart s v w) := by
  rw [tiltedZ_eq hz] at ht
  exact pos_of_mul_pos_right ht (mul_pos (norm_pos _ _) hz).le

structure TiltOrder (F : Ensemble α) (H : Ensemble β) (s v w : ℝ) : Prop where
  pos : 0 < F.tiltedZ s v w
  lifted : 0 < H.tiltedZ s v w
  le : F.tilted s v w ≤ H.tilted s v w

theorem TiltOrder.moments (h : F.TiltOrder H s v w) (hf : 0 < F.Z) (hh : 0 < H.Z) :
    F.data.Ordered H.data (constPart s v w)
      (leftPart s v w) (rightPart s v w) (pairPart s v w) := by
  refine ⟨weight_pos hf h.pos,weight_pos hh h.lifted,?_⟩
  rw [← tilted_eq hf, ← tilted_eq hh]
  exact h.le

theorem TiltOrder.family (h : F.TiltOrder H s v v) (hf : 0 < F.Z) (hh : 0 < H.Z) :
    F.data.Ordered H.data (1+s*v^2) (v*(1-s)) (v*(1-s)) (s+v^2) := by
  have he := h.moments hf hh
  unfold constPart leftPart rightPart pairPart at he
  rw [show v-s*v = v*(1-s) by ring,show s*v*v = s*v^2 by ring,← sq] at he
  exact he

theorem small_response {ψ : ℝ} (hz : 0 < F.Z)
    (ht : 0 < F.tiltedZ 0 v v) (hlt : ψ < π/2)
    (h : ∀ x, |F.arg v v x| ≤ ψ) : F.data.retained v ≤ tan ψ := by
  have hi : ∀ a, |F.i a| = 1 := by
    intro x
    rcases F.hi x with he|he <;> simp [he]
  have hp : 0 < ∑ x, F.w x * cos (F.arg v v x) := by
    simpa [tiltedZ,factor] using ht
  rw [← retained_eq hz]
  simpa [tilted,tiltedZ,tiltedD,factor] using
    phase_bound hlt F.w (F.arg v v) F.i (fun x => (F.pos x).le) h (fun x => (hi x).le) hp

end Ensemble
end
end StarCover
