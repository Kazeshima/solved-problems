import StarCover.Normalization

/-! Removing and restoring the angle at the marked site. All comparisons
are made where the denominators at both ends are positive. -/

namespace StarCover
noncomputable section
namespace Ensemble

variable {α β : Type*} [Fintype α] [Fintype β]
variable (F : Ensemble α) (H : Ensemble β)

/-- Partition function after the additional reduction at the marked
site, divided by cos θ, where t = tan θ. -/
def pinZ (t s v w : ℝ) := F.tiltedZ s v w + t*F.tiltedD s v w

def pinM (t s v w : ℝ) :=
  (F.tiltedD s v w - t*F.tiltedZ s v w) / F.pinZ t s v w

structure PinOrder (F : Ensemble α) (H : Ensemble β) (t s v w : ℝ) : Prop where
  z : 0 < F.tiltedZ s v w
  h : 0 < H.tiltedZ s v w
  zp : 0 < F.pinZ t s v w
  hp : 0 < H.pinZ t s v w
  nn : 0 ≤ F.pinM t s v w
  le : F.pinM t s v w ≤ H.pinM t s v w

variable {F H} {t s v w : ℝ}

theorem PinOrder.floor (h : F.PinOrder H t s v w) : t ≤ F.tilted s v w := by
  have hn := (le_div_iff₀ h.zp).mp h.nn
  rw [tilted,le_div_iff₀ h.z]
  linarith

theorem PinOrder.order (h : F.PinOrder H t s v w) : F.TiltOrder H s v w := by
  have hn := (div_le_div_iff₀ h.zp h.hp).mp h.le
  unfold pinZ at hn
  refine ⟨h.z,h.h,?_⟩
  rw [tilted,tilted,div_le_div_iff₀ h.z h.h]
  apply le_of_mul_le_mul_left _ (show 0 < 1+t^2 by positivity)
  linarith only [hn]

/-- These are the six-vertex inputs. They concern only the configurations
left after elimination. There is no comparison assumption at the central
spin. The reductions v,w only affect the two selected copies, and the
edge reduction a only affects the edge between these two copies. -/
structure Law (F : Ensemble α) (H : Ensemble β) (t s : ℝ) : Prop where
  base : 0 < F.Z
  lift : 0 < H.Z
  pin : ∀ a ∈ Set.Icc (0:ℝ) s, ∀ v ∈ Set.Icc (0:ℝ) t, ∀ w ∈ Set.Icc (0:ℝ) t,
    F.PinOrder H t a v w
  mono : ∀ v ∈ Set.Icc (0:ℝ) t, ∀ w ∈ Set.Icc (0:ℝ) t,
    F.tilted s t t ≤ F.tilted 0 v w

theorem Law.complete (h : F.Law H t s) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    F.data.Compared H.data t s := by
  have ez : (0:ℝ) ∈ Set.Icc (0:ℝ) s := ⟨le_rfl,hs⟩
  have ep : s ∈ Set.Icc (0:ℝ) s := ⟨hs,le_rfl⟩
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) t := ⟨le_rfl,ht⟩
  have p : t ∈ Set.Icc (0:ℝ) t := ⟨ht,le_rfl⟩
  have hs₀ := h.base
  have hs₁ := h.lift
  constructor
  · simpa [constPart,leftPart,rightPart,pairPart] using
      (h.pin 0 ez 0 z 0 z).order.moments hs₀ hs₁
  · exact fun v hv => (h.pin s ep v hv v hv).order.family hs₀ hs₁
  · intro v hv
    rw [← deleted_eq hs₀]
    exact (h.pin s ep v hv v hv).floor
  · simpa using (h.pin 0 ez t p t p).order.family hs₀ hs₁
  · simpa [constPart,leftPart,rightPart,pairPart] using
      (h.pin 0 ez t p 0 z).order.moments hs₀ hs₁
  · simpa [constPart,leftPart,rightPart,pairPart] using
      (h.pin 0 ez 0 z t p).order.moments hs₀ hs₁
  · rw [← deleted_eq hs₀,← retained_eq hs₀]
    exact h.mono _ p _ p
  · rw [← deleted_eq hs₀]
    simpa [tilted_eq hs₀,constPart,leftPart,rightPart,pairPart] using h.mono _ p _ z
  · rw [← deleted_eq hs₀]
    simpa [tilted_eq hs₀,constPart,leftPart,rightPart,pairPart] using h.mono _ z _ p

end Ensemble
end
end StarCover
