import ConvexPatterns.Endpoint

/-! Unbounded minimal forbidden patterns for k at least three. -/
namespace ConvexPatterns
open LocalConvex List

variable {k t m : ℕ}

def steep (d m : ℕ) := 1 :: 0 :: trail 2 d m

theorem steep_perm (d m : ℕ) : steep d m ~ range (d+2*(m+2)+2) := by
  rw [range_eq_range',range'_succ,range'_succ]
  exact (Perm.swap _ _ _).trans (.cons _ (.cons _ (trail_perm 2 d m)))

theorem steep_forbidden (t m : ℕ) : ¬ Realized (t+3) (steep (t+1) m) := by
  obtain ⟨x,y,h,_⟩ := trail_shape 2 (t+1) m 1 (by decide)
  obtain ⟨s,hs⟩ := h.left
  exact forced (x:=1) (y:=2+(t+1)) ⟨[],(2+(t+1)+2)::s,by simp [steep,hs]⟩ (by omega)

theorem steep_short_left (t m : ℕ) : Fits (t+3) (0 :: trail 2 (t+1) m) := by
  apply fits_drop (n:=t+1+2*(m+2)+1) 1 (by decide)
  · intro hm
    have := mem_trail_lb (show 1 ∈ trail 2 (t+1) m by simpa using hm)
    omega
  · rw [map_cons,show lower 1 0 = 0 by rfl,lower_shift (c:=1) (by decide)]
    constructor
    · rw [range_eq_range',range'_succ]
      exact .cons _ (trail_perm _ _ _)
    · obtain ⟨x,y,h,_⟩ := trail_shape 1 (t+1) m (t+3) (by omega)
      exact h.prepend (by omega)

theorem steep_short_right (t m : ℕ) : Fits (t+3) (1 :: 0 :: trail 3 t m) := by
  apply fits_drop (n:=t+2*(m+2)+2) 2 (by decide)
  · intro hm
    have := mem_trail_lb (show 2 ∈ trail 3 t m by simpa using hm)
    omega
  · rw [map_cons,map_cons,show lower 2 0 = 0 by rfl,show lower 2 1 = 1 by rfl,
        lower_shift (c:=2) (by decide)]
    obtain ⟨x,y,h,_⟩ := trail_shape 2 t m (t+3) (by omega)
    exact ⟨steep_perm _ _,h.prepend_two (by omega) (by omega)⟩

theorem steep_minimal (t m : ℕ) : Minimal (t+3) (steep (t+1) m) := by
  refine minimal_of_ends (steep_forbidden t m) (a:=1) (b:=2) rfl ?_
    (steep_short_left t m) (steep_short_right t m)
  simp [steep,trail_last]

end ConvexPatterns
