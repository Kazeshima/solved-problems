import FiniteCoupling.Split
import FiniteCoupling.Corner

/-! A free spectral gap and an interaction norm bound give the two-block
estimates for any isometric embedding of the free ground space. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

structure FreePart (q q₀ : Op V) (E : W →ₗ[ℂ] V) (h g β a : ℝ) where
  B : Op V
  iso : ∀ x, adjoint E (E x) = x
  norm : ∀ x, ‖ham q₀ x‖ ≤ a * ‖x‖
  energy : ∀ x, form (ham q) x = h * ‖x‖^2 + g * form B x + form (ham q₀) x
  gap : ∀ x, β * ‖x-E (adjoint E x)‖^2 ≤ form B x
  minimum : ∀ x, form B (E x) = 0

namespace FreePart
variable {q q₀ : Op V} {E : W →ₗ[ℂ] V} {h g β a : ℝ} (s : FreePart q q₀ E h g β a)
include s

theorem norm_embed (x : W) : ‖E x‖ = ‖x‖ := by
  have he : ⟪E x,E x⟫_ℂ = ⟪x,x⟫_ℂ := by rw [← adjoint_inner_left E,s.iso]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x,← he,← norm_eq_sqrt_re_inner]

theorem split (x : V) :
    ‖x‖^2 = ‖E (adjoint E x)‖^2 + ‖x-E (adjoint E x)‖^2 := by
  have hu : ⟪x,E (adjoint E x)⟫_ℂ = ⟪adjoint E x,adjoint E x⟫_ℂ := by
    rw [adjoint_inner_left]
  rw [norm_sub_sq (𝕜 := ℂ),hu,inner_self_eq_norm_sq_to_K,s.norm_embed]
  change ‖x‖^2 = ‖adjoint E x‖^2 +
    (‖x‖^2 - 2*Complex.re ((‖adjoint E x‖:ℂ)^2) + ‖adjoint E x‖^2)
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem trial_upper {z : W} (hz : ‖z‖ = 1) : form (cut E (ham q₀)) z ≤ a := by
  have he := s.norm_embed z
  rw [hz] at he
  rw [cut_form,form]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (by simpa [he] using s.norm (E z))))

def make (m δ : ℝ) (hh : 0 < h) (hg : 0 < g) (hb : 0 < β) (hd : 0 < δ) :
    Split q where
  A := ham q₀
  B := s.B
  P := E ∘ₗ adjoint E
  h := h
  g := g
  β := β
  a := a
  m := m
  w := δ
  hp := hh
  gp := hg
  bp := hb
  wp := hd
  hA := ham_symm q₀
  positive := by intro x; rw [form_ham]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  norm := s.norm
  energy := s.energy
  split := s.split
  gap := s.gap
  minimum := by
    intro x hx
    rw [← hx]
    exact s.minimum _

end FreePart
end FiniteCoupling
