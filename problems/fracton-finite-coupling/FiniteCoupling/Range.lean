import FiniteCoupling.Lattice
import FiniteCoupling.Rotated
import FiniteCoupling.Trial
import FiniteCoupling.Subdivision
import FiniteCoupling.Exchange
import FiniteCoupling.Kramers
import FiniteCoupling.Rounding

/-! Composition of the finite-window and large-coupling theorems.
The data of the finite matrices are supplied by the independent integer
checks and the written identification with the selected sectors. -/

noncomputable section
namespace FiniteCoupling

theorem limits :
    limitG 1 3 = 8224 ∧ limitG 1 4 = 31300 ∧
    limitG 3 1 = 8224 ∧ limitG 4 1 = 31300 := by
  norm_num [limitG,volume,side,max_def]

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n m : ℕ} {u q₀ D D' P R C : Op V}
  {E : W →ₗ[ℂ] V} {Q : Op H} {g : ℝ}

/-- The bounded part is a variational certificate. It asserts an
inequality on the retained sectors and one explicit trial bound. -/
theorem finite_width (hm : m = 3 ∨ m = 4) (hg : g ≠ 0)
    (L : Fourier 1 (Empty.elim : Empty → Fin m) g u q₀ D E)
    (h : Spectators Q (total u q₀ |g|) (m+2))
    (d : LocalDerivative (total u q₀ |g|))
    (s : Halves (total u q₀ |g|) P R C)
    (check : 0 < |g| → |g| ≤ 40000 →
      ∃ t, Nonempty (IndexOne (total u q₀ |g|) P R t)) :
    ∃ e, 0 < e ∧ Ground Q e (2^(m+1+3)) := by
  rcases le_or_gt |g| 40000 with hb|hb
  · obtain ⟨_,⟨a⟩⟩ := check (abs_pos.mpr hg) hb
    obtain ⟨e,he,_,ha⟩ := a.count s d
    rw [show m+1+3 = (m+2)+2 by omega,pow_add]
    exact ⟨e,he,h.transfer ha⟩
  · apply two (by omega) _ L h
    rcases hm with rfl|rfl <;> linarith [limits.1,limits.2.1]

/-- At height two, D' is the number of transverse-even c's, whereas D
in the large-coupling proof is the difference of the species counts. -/
theorem finite_height (hn : n = 3 ∨ n = 4) (hg : g ≠ 0)
    (L : Fourier n (_root_.id : Fin 1 → Fin 1) g u q₀ D E)
    (h : Spectators Q (total u q₀ |g|) (n+1))
    (d : LocalDerivative (total u q₀ |g|))
    (s : Symmetry (total u q₀ |g|) D')
    (r : Reflected (total u q₀ |g|) D')
    (check : 0 < |g| → |g| ≤ 40000 →
      ∃ t, Nonempty (RotatedTest (total u q₀ |g|) D' t)) :
    ∃ e, 0 < e ∧ Ground Q e (4*2^(n+1)) := by
  rcases le_or_gt |g| 40000 with hb|hb
  · obtain ⟨_,⟨a⟩⟩ := check (abs_pos.mpr hg) hb
    obtain ⟨e,he,_,ha⟩ := a.count s r d
    rw [Nat.mul_comm]
    exact ⟨e,he,h.transfer ha⟩
  · apply wide (by omega) (by decide) _ L h
    rcases hn with rfl|rfl <;> linarith [limits.2.2.1,limits.2.2.2]

end FiniteCoupling
