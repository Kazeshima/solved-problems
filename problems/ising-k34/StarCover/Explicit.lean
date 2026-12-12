import StarCover.Gap

/-!
Sheet-independent upper bound. The equations for the comparison time
are precisely those of Lemma 11.16. The inequality for the average
is the conclusion of Proposition 11.15 with the coefficient weakened
from 2(1−1/m)√q to √q.
-/

namespace StarCover
noncomputable section
namespace K34
open Real Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P : Parameters} {D : Wiring ι} {θ b τ : ℝ}

/-- The single argument b is the square root of the weight of the
weakest fundamental walk for an optimal spanning tree. -/
structure Time (P : Parameters) (b θ : ℝ) : Prop where
  coeff : b ∈ Icc (0:ℝ) 1
  angle : θ ∈ Ioo (0:ℝ) (π/2)
  nn : 0 ≤ profile P θ
  phase : θ + arctan (profile P θ) + arcsin (b*sin θ) = π/2
  cotangent : cos θ / sin θ = restore b (profile P θ)

theorem explicit_bound (hh : First (uniform P D) τ) (h : Time P b θ)
    (six : (∀ y ∈ Ioo (0:ℝ) θ, 0 < uniform P D y) → ∀ d, Inputs P D θ d)
    (fibre : (∀ y ∈ Ioc (0:ℝ) θ, 0 < uniform P D y) →
      restore b (average P D θ) < cos θ / sin θ) :
    τ ≤ θ := by
  by_contra! hlt
  have hn : ∀ y ∈ Ioc (0:ℝ) θ, 0 < uniform P D y :=
    fun y hy => hh.2.2 y ⟨hy.1,hy.2.trans_lt hlt⟩
  have hi := six (fun y hy => hn y ⟨hy.1,hy.2.le⟩)
  obtain ⟨d⟩ := ‹Nonempty ι›
  have ht := time_floor h.angle.1.le h.angle.2 (hi d).i.region.z h.coeff.2 h.phase
  have hc := restore_mono h.coeff.1 h.nn (profile_le_average hi ht h.angle.2)
  rw [← h.cotangent] at hc
  exact (fibre hn).not_le hc

end K34
end
end StarCover
