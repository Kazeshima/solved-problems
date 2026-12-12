import Toothpick.Corrections

/-! Local equivalence between the eight-arc and six-edge tests. -/

namespace Toothpick

variable (s : Bool) (n : ℕ) {x y : ℤ}

theorem left_iff (h : x ≤ y) :
    Heart (Q s (n+2)) (x-1) y .left ↔ Frame n x y .left := by
  rw [Heart, tip_left s n h, Frame, Tall]
  by_cases he : (x+y)%2 = 0
  · rw [lobes_left s n h he]
    constructor
    · rintro ⟨⟨_, _, hm⟩, ht, a, b, g, c⟩
      exact ⟨he, hm, ht, a, b, (left_inputs h he ht hm).2.mp g, c⟩
    · rintro ⟨_, hm, ht, a, b, g, c⟩
      obtain ⟨hr, hin⟩ := left_inputs h he ht hm
      exact ⟨⟨he, hr, hm⟩, ht, a, b, hin.mpr g, c⟩
  · simp [he]

theorem right_iff (h : x < y) :
    Heart (Q s (n+2)) (x-1) y .right ↔ Frame n x y .right := by
  rw [Heart, tip_right s n (by omega), off_east n h, Frame, Tall]
  by_cases he : (x+y)%2 = 0
  · rw [lobes_right s n h he]
    constructor
    · rintro ⟨⟨_, _, hm⟩, rest⟩
      exact ⟨he, hm, rest⟩
    · rintro ⟨_, hm, ht, rest⟩
      have hl : T n (x-1) y := by
        rcases t_parent_x he ht with hr | hl | hh
        · omega
        · exact hl
        · exact (hm hh).elim
      exact ⟨⟨he, hl, hm⟩, ht, rest⟩
  · simp [he]

theorem up_iff (h : x ≤ y) :
    Heart (Q s (n+2)) (x-1) y .up ↔ Frame n x y .up := by
  rw [Heart, tip_up s n h, Frame, Wide]
  by_cases ho : (x+y)%2 = 1
  · rw [lobes_up s n h ho]
    constructor
    · rintro ⟨⟨_, _, hm⟩, rest⟩
      exact ⟨ho, hm, rest⟩
    · rintro ⟨_, hm, ht, rest⟩
      exact ⟨⟨ho, (t_parent_y ho ht).resolve_right hm, hm⟩, ht, rest⟩
  · simp [ho]

theorem down_iff (h : x ≤ y) :
    Heart (Q s (n+2)) (x-1) y .down ↔ Frame n x y .down := by
  rw [Heart, tip_down s n h, Frame, Wide]
  by_cases ho : (x+y)%2 = 1
  · rw [lobes_down s n h ho]
    constructor
    · rintro ⟨⟨_, _, hm⟩, ht, a, g, b, c⟩
      exact ⟨ho, hm, ht, a, (down_input h ho hm c).mp g, b, c⟩
    · rintro ⟨_, hm, ht, a, g, b, c⟩
      exact ⟨⟨ho, (t_parent_y ho ht).resolve_left hm, hm⟩,
        ht, a, (down_input h ho hm c).mpr g, b, c⟩
  · simp [ho]

/-- At x = y, only a leftward frame is taken on this side of the fold. -/
theorem local_iff (h : x ≤ y) (d : Dir) :
    Heart (Q s (n+2)) (x-1) y d ↔ Frame n x y d ∧ (x < y ∨ d = .left) := by
  cases d with
  | left => simp [left_iff s n h]
  | right =>
    by_cases hw : x = y
    · subst y
      simp [no_wall_right s n]
    · have ht : x < y := by omega
      simp [right_iff s n ht, ht]
  | up =>
    rw [up_iff s n h, Frame, Wide]
    exact ⟨fun a => ⟨a, .inl (by have := a.1; omega)⟩, And.left⟩
  | down =>
    rw [down_iff s n h, Frame, Wide]
    exact ⟨fun a => ⟨a, .inl (by have := a.1; omega)⟩, And.left⟩

end Toothpick
