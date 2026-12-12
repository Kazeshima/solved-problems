import FiniteCoupling.FreePart
import FiniteCoupling.Diagonal
import FiniteCoupling.Edges

/-! The exact four-state theorem before substituting the Fourier weights.
The two possible orientations correspond to the ordinary particle-number
difference and the special charge at horizontal length two. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

variable {V W I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {F : Clifford W (Free I J)} {w : I → J → ℝ}
  {E : W →ₗ[ℂ] V} {q q₀ D : Op V} {h g β a δ : ℝ}

def charge (k : ℝ) (low : Bool) (b : Bool × Bool) :=
  bit b.1 + (if b.2 = low then 0 else k - 1)

structure Graded (O : Occupations F) (E : W →ₗ[ℂ] V) (s : Symmetry q D) where
  low : Bool
  symmetric : D.IsSymmetric
  grade : ∀ b, E (O.B (polarized b)) ∈ Level D (charge s.k low b)

theorem Graded.excludes {O : Occupations F} {s : Symmetry q D}
    (d : Graded O E s) (x : V) (hx : D x = -x) :
    (O.overlap ∘ₗ adjoint E) x = 0 := by
  funext b
  have hd : 0 ≤ charge s.k d.low b := by
    unfold charge
    exact add_nonneg (bit_nonneg _) (by split; exact le_rfl; exact sub_nonneg.mpr s.hk.le)
  have he : x ∈ Level D (-1) := by simpa [mem_level] using hx
  have hz := level_orthogonal d.symmetric (show charge s.k d.low b ≠ -1 by linarith)
    (d.grade b) he
  change ⟪O.B (polarized b),adjoint E x⟫_ℂ = 0
  rw [adjoint_inner_right,hz]

theorem strong [Nonempty J] (s : Symmetry q D) (fr : FreePart q q₀ E h g β a)
    (O : Occupations F) (d : Graded O E s) (r : Edges F w E q₀)
    (cp : Cut w δ) (hg : 0 < g) (hh : 0 < h) (hb : 0 < β) (hd : 0 < δ)
    (hcut : a^2 < δ * (g*β-a)) :
    ∃ e₀, 0 < e₀ ∧ e₀ ≤ h+a ∧ Ground q e₀ 4 := by
  obtain ⟨m,hm⟩ := r.extract
  have hs : (cut E (ham q₀)).IsSymmetric :=
    (isSymmetric_iff_isSelfAdjoint _).mpr r.derivatives.self
  let z := O.B (polarized (false,d.low))
  have hz : ‖z‖ = 1 := O.B.norm_eq_one _
  have htrial : form (cut E (ham q₀)) z = m := O.trial w hm _
  have hma := fr.trial_upper hz
  rw [htrial] at hma
  have hdn : D (E z) = 0 := by
    have e := mem_level.mp (d.grade (false,d.low))
    simp only [charge,bit,Bool.false_eq_true,if_false,if_true,zero_add,
      Complex.ofReal_zero,zero_smul] at e
    exact e
  have hn : E z ≠ 0 := norm_ne_zero_iff.mp (by rw [fr.norm_embed,hz]; norm_num)
  let p := O.overlap ∘ₗ adjoint E
  have hw : finrank ℂ (Bool × Bool → ℂ) ≤ 4 := by simp [finrank_pi]
  have hmin (x : V) (hx : p x = 0) :
      (m+δ)*‖E (adjoint E x)‖^2 ≤ form (ham q₀) (E (adjoint E x)) := by
    rw [fr.norm_embed,← cut_form]
    exact O.gap hs cp hm _ hx
  have ct : a^2 < δ * (g*β-m) :=
    hcut.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hma _) hd.le)
  have ht : form (ham q₀) (E z) = m * ‖E z‖^2 := by
    rw [fr.norm_embed,hz,one_pow,mul_one,← cut_form,htrial]
  have hp : E (adjoint E (E z)) = E z := by rw [fr.iso]
  obtain ⟨e₀,hE,hbnd,hgr⟩ := (fr.make m δ hh hg hb hd).count s (p := p) hw
    d.excludes ct hmin hn hdn hp ht
  exact ⟨e₀,hE,hbnd.trans (add_le_add_left hma h),hgr⟩

end FiniteCoupling
