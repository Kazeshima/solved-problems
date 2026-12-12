import StarCover.ZeroAngle

/-!
Interface to the six-vertex results in Watanabe. It separates the
inequality for a genuine cover, where every copy has the reduced
parameters, from monotonicity on one graph.
-/

namespace StarCover
noncomputable section
namespace Ensemble
open Real Set

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- At every copy, subtract the whole angle θ at the first terminal,
arctan v at the second, arctan w at the third. Weaken the opposite edge
by multiplying by 1−a σⱼ σₖ. -/
def allWeight (H : ι → Ensemble β) (d : ι) (a : ℝ) (x : β) :=
  (H d).w x * ∏ j, (H j).factor a x

def allArg (H : ι → Ensemble β) (d : ι) (θ v w : ℝ) (x : β) :=
  (H d).phase x - ∑ j, (θ*(H j).i x + arctan v*(H j).j x + arctan w*(H j).k x)

def allResponse (H : ι → Ensemble β) (d : ι) (θ a v w : ℝ) :=
  (∑ x, allWeight H d a x * ((H d).i x * sin (allArg H d θ v w x))) /
  (∑ x, allWeight H d a x * cos (allArg H d θ v w x))

/-- The first-region and monotonicity hypotheses in the reduced graph.
They are standard Ising inputs and are not postulated as axioms. -/
structure Region (F : Ensemble α) (H : ι → Ensemble β) (d : ι) (θ s : ℝ) : Prop where
  z : 0 < F.Z
  h : 0 < (H d).Z
  local_pos : ∀ a ∈ Icc (0:ℝ) s, ∀ v ∈ Icc (0:ℝ) (tan θ), ∀ w ∈ Icc (0:ℝ) (tan θ),
    0 < F.tiltedZ a v w ∧ 0 < (H d).tiltedZ a v w ∧
    0 < F.vanishZ θ a v w ∧ 0 < (H d).vanishZ θ a v w
  nonnegative : ∀ a ∈ Icc (0:ℝ) s, ∀ v ∈ Icc (0:ℝ) (tan θ), ∀ w ∈ Icc (0:ℝ) (tan θ),
    0 ≤ F.vanish θ a v w
  base_mono : ∀ v ∈ Icc (0:ℝ) (tan θ), ∀ w ∈ Icc (0:ℝ) (tan θ),
    F.tilted s (tan θ) (tan θ) ≤ F.tilted 0 v w
  lift_mono : ∀ a ∈ Icc (0:ℝ) s, ∀ v ∈ Icc (0:ℝ) (tan θ), ∀ w ∈ Icc (0:ℝ) (tan θ),
    allResponse H d θ a v w ≤ (H d).vanish θ a v w

/-- Only responses on a true cover, with the entire marked fibre at
angle zero. This condition is supplied by Proposition 7.23(b). -/
def NoInversion (F : Ensemble α) (H : ι → Ensemble β) (d : ι) (θ s : ℝ) :=
  ∀ a ∈ Icc (0:ℝ) s, ∀ v ∈ Icc (0:ℝ) (tan θ), ∀ w ∈ Icc (0:ℝ) (tan θ),
    F.vanish θ a v w ≤ allResponse H d θ a v w

structure Input (F : Ensemble α) (H : ι → Ensemble β) (d : ι) (θ s : ℝ) : Prop where
  region : F.Region H d θ s
  comparison : F.NoInversion H d θ s

variable {F : Ensemble α} {H : ι → Ensemble β} {d : ι} {θ s : ℝ}

theorem Input.law (h : F.Input H d θ s) (ht : 0 ≤ θ) (hlt : θ < π/2) :
    F.Law (H d) (tan θ) s := by
  refine ⟨h.region.z,h.region.h,?_,h.region.base_mono⟩
  intro a ha v hv w hw
  obtain ⟨h1,h2,h3,h4⟩ := h.region.local_pos a ha v hv w hw
  refine ⟨h1,h2,F.pin_pos ht hlt h3,(H d).pin_pos ht hlt h4,?_,?_⟩
  · rw [← F.vanish_eq ht hlt]
    exact h.region.nonnegative a ha v hv w hw
  · rw [← F.vanish_eq ht hlt,← (H d).vanish_eq ht hlt]
    exact (h.comparison a ha v hv w hw).trans (h.region.lift_mono a ha v hv w hw)

end Ensemble
end
end StarCover
