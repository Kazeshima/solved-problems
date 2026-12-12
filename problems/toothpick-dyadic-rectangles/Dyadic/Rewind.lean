import Dyadic.Birth

/-! Earliest witnesses for each of the four families of dimensions. -/

namespace Sieve

theorem Face.rewind {n m : ℤ} {a : Box} (f : Face n a) (hm : m ≤ n)
    (v : ∀ {x y}, (x = a.l ∨ x = a.r) → a.b ≤ y → y < a.t → V n x y → V m x y)
    (h : ∀ {x y}, a.l ≤ x → x < a.r → (y = a.b ∨ y = a.t) → H n x y → H m x y) :
    Face m a := by
  refine ⟨f.proper, ?_, ?_⟩
  · intro x y h₁ h₂ h₃ h₄
    exact ⟨fun hv => (f.v h₁ h₂ h₃ h₄).mp (V_keep hm hv),
      fun hx => v hx h₃ h₄ ((f.v h₁ h₂ h₃ h₄).mpr hx)⟩
  · intro x y h₁ h₂ h₃ h₄
    exact ⟨fun hh => (f.h h₁ h₂ h₃ h₄).mp (H_keep hm hh),
      fun hy => h h₁ h₂ hy ((f.h h₁ h₂ h₃ h₄).mpr hy)⟩

variable {p k : ℤ}

theorem early_east (g : Power p) : Face (4*p-1) (east p) := by
  have h := east_face g.double g le_rfl
  rw [show 2*(2*p) = 4*p by omega] at h
  apply h.rewind (by omega)
  · intro x y _ _ _ hv
    exact V_earlier hv (by omega)
  · intro x y _ _ ht hh
    simp only [east] at ht
    exact H_earlier hh (by omega)

theorem early_north (g : Power p) : Face (4*p) (north p) := by
  rw [show 4*p = 2*(2*p) by omega]
  exact north_face g.double g le_rfl

theorem early_west (g : Power p) : Face (8*p-1) (westArm (2*p) p) := by
  have hp := g.pos
  have h := west_face g.double g le_rfl
  rw [show 2*(2*(2*p)) = 8*p by omega] at h
  apply h.rewind (by omega)
  · intro x y _ _ _ hv
    exact V_earlier hv (by omega)
  · intro x y hl hr ht hh
    simp only [westArm] at hl hr ht
    rcases ht with rfl | rfl
    · exact H_keep (by omega) (g.double.base.wallH (by omega) (by omega))
    · exact H_earlier hh (by omega)

theorem early_south (g : Power p) : Face (8*p-2) (southArm (2*p) p) := by
  have hp := g.pos
  have h := south_face g.double g le_rfl
  rw [show 2*(2*(2*p)) = 8*p by omega] at h
  apply h.rewind (by omega)
  · intro x y hx hl hr hv
    simp only [southArm] at hx hl hr
    rcases hx with rfl | rfl
    · exact V_keep (by omega) (g.double.base.wallV (by omega) (by omega))
    · rw [show 8*p-2 = 8*p-1-1 by omega]
      exact V_earlier (V_earlier hv (by omega)) (by omega)
  · intro x y hl hr ht hh
    simp only [southArm] at hl hr ht
    by_cases hw : y = 2*p
    · subst y
      exact H_keep (by omega) (g.double.base.wallH (by omega) (by omega))
    · have hpar := g.base.parity
      rw [show 8*p-2 = 8*p-1-1 by omega]
      exact H_earlier (H_earlier hh (by omega)) (by omega)

end Sieve
