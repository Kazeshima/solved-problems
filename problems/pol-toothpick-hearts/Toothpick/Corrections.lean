import Toothpick.Lobes

/-! Boundary conditions forced by a candidate heart or rectangular face. -/

namespace Toothpick

variable {n : ℕ} {x y : ℤ}

theorem left_inputs (h : x ≤ y) (he : (x+y)%2 = 0)
    (ht : T n x y) (hm : ¬T n (x-1) y) :
    eastInput n x y ∧ (eastInput n (x-1) (y-1) ↔ T n x (y-1)) := by
  by_cases hw : x = y
  · subst y
    have hc := (diag n x).mp ht
    have hx : x ≤ 0 := by
      by_contra hp
      exact hm ((diag_left n (by omega)).mpr (by omega))
    rw [diag_east, diag_east, gate_negative n (i := x-1) (by omega), show x-1+1 = x by omega]
    exact ⟨by unfold Gate; omega, Iff.rfl⟩
  · rw [off_east n (by omega), off_east n (by omega), show x-1+1 = x by omega]
    rcases t_parent_x he ht with hr | hl | hh
    · omega
    · exact (hm hl).elim
    · exact ⟨hh, Iff.rfl⟩

theorem down_input (h : x ≤ y) (ho : (x+y)%2 = 1)
    (hm : ¬T n x (y-1)) (ht : T n (x+1) y) :
    eastInput n x (y-1) ↔ T n (x+1) (y-1) := by
  by_cases hw : x = y-1
  · have hy : y = x+1 := by omega
    rw [← hw, diag] at hm
    rw [hy, diag] at ht
    rw [← hw, diag_east, gate_negative n (by omega)]
  · exact off_east n (by omega)

theorem no_wall_right (s : Bool) (n : ℕ) (i : ℤ) :
    ¬Heart (Q s (n+2)) (i-1) i .right := by
  intro h
  have ha := ((tip_right s n (x := i) (y := i) (by omega)).mp h.1).2.1
  have hs := h.2.2.2.1
  rw [show i-1+1 = i by omega, q_line] at hs
  have hz : i = 0 := hs
  subst i
  exact t_axis n (by omega) ha

end Toothpick
