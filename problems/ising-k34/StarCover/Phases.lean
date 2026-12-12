import StarCover.Model

/-! Bound the phase of each residual base configuration, including
the three ways to set two terminal angles to zero. -/

namespace StarCover
noncomputable section
namespace K34
open Real

variable (P : Parameters) {θ : ℝ} (x : Spins Unit)

theorem spin_scaled (b : Bool) (ht : 0 ≤ θ) :
    -θ ≤ θ*spin b ∧ θ*spin b ≤ θ := by
  apply abs_le.mp
  rw [abs_mul,spin_abs,mul_one,abs_of_nonneg ht]

theorem load_bounds (ht : 0 ≤ θ) :
    |(reduced P base θ ()).phase x| ≤ 6*θ := by
  simp only [reduced,Fintype.sum_unique,load]
  apply abs_le.mpr
  obtain ⟨ha,hb⟩ := spin_scaled (x.1 0 ()) ht
  obtain ⟨hc,hd⟩ := spin_scaled (x.1 1 ()) ht
  obtain ⟨he,hf⟩ := spin_scaled (x.1 2 ()) ht
  obtain ⟨hg,hh⟩ := spin_scaled (x.2 0 ()) ht
  obtain ⟨hi,hj⟩ := spin_scaled (x.2 1 ()) ht
  obtain ⟨hk,hl⟩ := spin_scaled (x.2 2 ()) ht
  constructor <;> linarith

theorem reduced_bounds (ht : 0 ≤ θ) (hlt : θ < π/2) :
    |(reduced P base θ ()).arg (tan θ) (tan θ) x| ≤ 4*θ ∧
    |(reduced P base θ ()).next.arg (tan θ) (tan θ) x| ≤ 4*θ ∧
    |(reduced P base θ ()).next.next.arg (tan θ) (tan θ) x| ≤ 4*θ := by
  have he := arctan_tan (show -(π/2) < θ by linarith [pi_pos]) hlt
  simp only [Ensemble.arg,Ensemble.next,reduced,Fintype.sum_unique,load,he,abs_le]
  obtain ⟨ha,hb⟩ := spin_scaled (x.1 0 ()) ht
  obtain ⟨hc,hd⟩ := spin_scaled (x.1 1 ()) ht
  obtain ⟨he,hf⟩ := spin_scaled (x.1 2 ()) ht
  obtain ⟨hg,hh⟩ := spin_scaled (x.2 0 ()) ht
  obtain ⟨hi,hj⟩ := spin_scaled (x.2 1 ()) ht
  obtain ⟨hk,hl⟩ := spin_scaled (x.2 2 ()) ht
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end K34
end
end StarCover
