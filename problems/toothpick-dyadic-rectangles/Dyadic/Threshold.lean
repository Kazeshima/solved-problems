import Dyadic.Delays

namespace Sieve

/-- At small sizes, several families can give the same ordered pair. -/
def Released (n w h p : ℤ) :=
  w = p ∧ h = 2 ∧ 4*p-1 ≤ n ∨
  w = 2 ∧ h = p ∧ 4*p ≤ n ∨
  w = 1 ∧ h = p ∧ 8*p-2 ≤ n ∨
  w = p ∧ h = 1 ∧ 8*p-1 ≤ n

variable {a : Box} {p n : ℤ}

theorem thick_release (g : Power p) (f : Face n a) (hs : Size a p 2) :
    Released n a.w a.h p := by
  by_cases ht : 4*p ≤ n
  · unfold Size at hs
    unfold Released
    omega
  obtain ⟨m,rfl⟩ := g
  have hf : Face (2*2^(m+1)) a := f.persist (by rw [rank_step]; omega)
  obtain ⟨u,d,i,hv,rfl⟩ := (dyadic_exact _ _).mp hf
  have hl : m ≤ i := by
    by_contra hn
    have hi := pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) (show i < m by omega)
    have hq := locate_size true (m+1) u d i
    have hb : thickness (localMode true u) d ≤ 2 := by
      cases localMode true u <;> cases d <;> simp [thickness]
    unfold Size at hs hq
    omega
  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have he : i = m := by omega
  subst u i
  rw [locate] at f ⊢
  cases d
  · have h := east_delay f
    simp only [part, Box.w, Box.h, east, Released]
    omega
  · have h := north_delay f
    simp only [part, Box.w, Box.h, north, Released]
    omega
  · have h := east_delay (undo_X f)
    simp only [part, Box.w, Box.h, east, Box.mirrorX, Released]
    omega
  · have h := north_delay (undo_Y f)
    simp only [part, Box.w, Box.h, north, Box.mirrorY, Released]
    omega

theorem thin_release (g : Power p) (hn : p ≠ 2) (f : Face n a) (hs : Size a p 1) :
    Released n a.w a.h p := by
  by_cases ht : 8*p ≤ n
  · unfold Size at hs
    unfold Released
    omega
  obtain ⟨m,rfl⟩ := g
  have hf : Face (2*2^(m+2)) a := f.persist (by rw [rank_step,rank_step]; omega)
  obtain ⟨u,d,i,hv,rfl⟩ := (dyadic_exact _ _).mp hf
  have hq := locate_size true (m+2) u d i
  unfold Size at hs hq
  have hb : thickness (localMode true u) d ≠ 2 := by omega
  have hd : d = .W ∨ d = .S := by
    cases hm : localMode true u <;> cases d <;> simp [hm, thickness] at hb ⊢
  have ht1 : thickness (localMode true u) d = 1 := by
    cases hm : localMode true u <;> cases d <;> simp [hm, thickness] at hb ⊢
  have he : i = m := by
    have hh : (2:ℤ)^i = 2^m := by omega
    by_cases h : i < m
    · have := pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) h
      omega
    by_cases h' : m < i
    · have := pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) h'
      omega
    omega
  subst i
  obtain ⟨e,rfl⟩ : ∃ e : Dir, u = [e] := by
    cases u with
    | nil => cases d <;> simp [localMode, thickness] at hb
    | cons e v =>
      simp only [List.length_cons] at hv
      have hv' : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨e,by rw [hv']⟩
  rw [locate, show m+2-1 = m+1 by omega, locate, rank_step (r := m)] at f ⊢
  obtain ⟨h0,hw,hh⟩ := undo_chart f
  rw [hw, hh]
  rcases hd with rfl | rfl
  · have h := west_delay (power m) h0
    simp only [part, Box.w, Box.h, westArm, Released]
    omega
  · have h := south_delay (power m) h0
    simp only [part, Box.w, Box.h, southArm, Released]
    omega

end Sieve
