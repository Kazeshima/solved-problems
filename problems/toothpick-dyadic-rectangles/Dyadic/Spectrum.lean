import Dyadic.Threshold

namespace Sieve

/-- All ordered side pairs present at an arbitrary stage. -/
theorem spectrum (n w h : ℤ) :
    (∃ a : Box, Face n a ∧ a.w = w ∧ a.h = h) ↔
      ∃ p : ℤ, Power p ∧ Released n w h p := by
  constructor
  · rintro ⟨a,f,rfl,rfl⟩
    obtain ⟨gw,gh,hl⟩ := f.allowed
    by_cases hw : a.w = 2
    · exact ⟨a.h,gh,thick_release gh f (.inr ⟨hw,rfl⟩)⟩
    by_cases hh : a.h = 2
    · exact ⟨a.w,gw,thick_release gw f (.inl ⟨rfl,hh⟩)⟩
    have := gw.pos
    have := gh.pos
    rcases hl with h₁ | h₂
    · exact ⟨a.h,gh,thin_release gh hh f (.inr ⟨by omega,rfl⟩)⟩
    · exact ⟨a.w,gw,thin_release gw hw f (.inl ⟨rfl,by omega⟩)⟩
  · rintro ⟨p,g,⟨rfl,rfl,ht⟩ | ⟨rfl,rfl,ht⟩ | ⟨rfl,rfl,ht⟩ | ⟨rfl,rfl,ht⟩⟩
    · refine ⟨_,(early_east g).persist ht,?_⟩
      simp only [Box.w, Box.h, east]
      omega
    · refine ⟨_,(early_north g).persist ht,?_⟩
      simp only [Box.w, Box.h, north]
      omega
    · refine ⟨_,(early_south g).persist ht,?_⟩
      simp only [Box.w, Box.h, southArm]
      omega
    · refine ⟨_,(early_west g).persist ht,?_⟩
      simp only [Box.w, Box.h, westArm]
      omega

/-- The area and short-side conditions are sharp in each orientation. -/
theorem possible (w h : ℤ) :
    (∃ (n : ℕ) (a : Box), Face n a ∧ a.w = w ∧ a.h = h) ↔
      Power w ∧ Power h ∧ (w ≤ 2 ∨ h ≤ 2) := by
  constructor
  · rintro ⟨n,a,f,rfl,rfl⟩
    exact f.allowed
  · rintro ⟨gw,gh,hl⟩
    have hw := gw.pos
    have hh := gh.pos
    let n := (8*(w+h)).toNat
    refine ⟨n,(spectrum _ _ _).mpr ?_⟩
    have hn : (n : ℤ) = 8*(w+h) := Int.toNat_of_nonneg (by omega)
    rcases hl with h₁ | h₂
    · exact ⟨h,gh,by unfold Released; omega⟩
    · exact ⟨w,gw,by unfold Released; omega⟩

end Sieve
