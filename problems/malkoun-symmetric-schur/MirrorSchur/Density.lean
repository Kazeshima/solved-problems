import MirrorSchur.Rounding

/-! Positive definite integer points, up to a common rescaling, are dense in the real positive cone. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def step (k : ℕ) : ℂ := ↑(1/(k:ℝ))
def scaled (M : ℕ → Mat (Fin n)) (k : ℕ) : Mat (Fin n) := (step k)^2 • M k

theorem step_zero : Tendsto step atTop (𝓝 0) := by
  simpa only [step, Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat

theorem grid_limit {M : Mat (Fin n)} (h : isReal M) :
    Tendsto (fun k : ℕ => step k • grid M k) atTop (𝓝 M) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have a : ((M i j).re:ℂ) = M i j := Complex.ext rfl (h i j).symm
  have p := (Complex.continuous_ofReal.tendsto _).comp (round_limit (M i j).re)
  rw [a] at p
  refine p.congr fun k => ?_
  simp only [Function.comp_apply, step, grid, smul_apply, smul_eq_mul, of_apply,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_one]
  ring

theorem gram_limit {M : Mat (Fin n)} (h : isReal M) :
    Tendsto (scaled (gramGrid M)) atTop (𝓝 (Mᴴ * M)) := by
  refine ((grid_limit h).star.mul (grid_limit h)).congr fun k => ?_
  simp only [star_eq_conjTranspose, conjTranspose_smul, step, Complex.star_def,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, scaled, gramGrid, sq]

theorem approximation {A : Mat (Fin n)} (a : A.PosSemidef) (r : isReal A) :
    ∃ B : ℕ → Mat (Fin n), (∀ k, (B k).PosDef ∧ integral (B k)) ∧
      Tendsto (scaled B) atTop (𝓝 A) := by
  obtain ⟨Y,Z,hY,hZ,rfl⟩ := real_squares a r
  refine ⟨lattice Y Z, fun k => ⟨lattice_pd _ _ _, lattice_integer _ _ _⟩, ?_⟩
  have h := ((step_zero.pow 2).smul (tendsto_const_nhds (x := (1 : Mat (Fin n))))).add
    ((gram_limit hY).add (gram_limit hZ))
  unfold scaled
  simpa only [scaled, lattice, smul_add, zero_pow (by decide : 2 ≠ 0), zero_smul, zero_add] using h

end
end MirrorSchur
