import SmallCoupling.Compressed
import SmallCoupling.CharacterChain
import SmallCoupling.Separated

/-! The quartic variational band grows exponentially with the number of cells. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Graded

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem residue_classes :
    Submodule.map L.K₀.subtype (harmonics L.δ) = LinearMap.range L.A.toLinearMap := by
  rw [L.residue_range,← L.K₀_T]
  ext v
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.property,(L.harmonic_iff x).mp h⟩
  rintro ⟨h,m⟩
  exact ⟨⟨v,h⟩,(L.harmonic_iff _).mpr m,rfl⟩

theorem residue_count :
    (finrank ℂ (LinearMap.range L.A.toLinearMap) : ℤ) = Fracton.count L.δ := by
  have t := (L.K₀.equivSubtypeMap (harmonics L.δ)).finrank_eq
  rw [L.residue_classes,harmonics_eq L.δ_nil] at t
  rw [← t]
  exact Fracton.ground_count _ L.δ_nil

theorem residue_bound {G : End ℂ V} {z : ℂ}
    (h : Homog G G L.Q₀.toLinearMap z) (hz : z ≠ 0)
    (u : Homog G G L.U.toLinearMap (-1)) (d : InDisk G) :
    ‖homTrace L.Q₀.toLinearMap G‖ ≤ (finrank ℂ (LinearMap.range L.A.toLinearMap) : ℝ) := by
  have m := harmonic_model (q := L.Q₀.toLinearMap) L.cubic_nil
  obtain ⟨F,v⟩ := induce m h
  have cyc : ∀ x, L.Q₀ x = 0 → L.Q₀ (L.U x) = 0 := by
    intro x hx
    simpa [hx] using (L.cubic_anti x).symm
  have a : Homog F F L.δ (-1) := induced_homog m h hz v
    (compressed_induced L.cubic_nil L.cubic_anti) cyc u
  have b := anti_bound a (induced_disk m h hz v d) L.δ_nil
  rwa [hom_trace_eq m h hz v,← L.residue_count,Int.cast_natCast] at b

variable {r : ℕ} (R : Chain (r+1) V)

/-- Any unit complex phase yields a signed lower bound. -/
theorem signed_multiplicity {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Data.close z (Data.state z r)‖ ≤ (finrank ℂ (LinearMap.range R.A.toLinearMap) : ℝ) := by
  obtain ⟨G,m,p,d,h,u,c⟩ := R.character hz
  have a : z ≠ 0 := fun t => by simp [t] at hz
  have b := R.residue_bound h a u d
  rw [c,norm_mul,Complex.norm_natCast] at b
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast p)).trans b

/-- An exponential bound for all positive lengths, with no unspecified constants. -/
theorem exponential :
    (4/Real.sqrt 3)^(r+1) - (2/Real.sqrt 3)^(r+1) - 2^(r+1) ≤
      (finrank ℂ (LinearMap.range R.A.toLinearMap) : ℝ) :=
  (Data.signed_lower r).trans (R.signed_multiplicity Data.zed_unit)

end Chain
end SmallCoupling
