import Finch.Cyclic

namespace Finch

variable {q x y r s t : ℕ} {a : ℕ → ℕ}

theorem Cascade.wrap (c : Cascade q a) (r : ℕ) : Wrap a (2^r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    intro x y hx hy
    interval_cases x <;> interval_cases y <;> simp [c.zero]
  | succ r ih =>
    rw [pow_succ']
    intro x y hx hy
    rcases Nat.le_total x (2^r) with hxl | hxr <;>
      rcases Nat.le_total y (2^r) with hyl | hyr
    · constructor
      · intro _
        rcases Nat.le_total (x+y) (2^r) with h | h
        · exact (ih hxl hyl).1 h
        · have hh := (ih hxl hyl).2 h
          have he := c.block (r := r) (j := x+y-2^r) (by omega)
          rw [show 2^r+(x+y-2^r) = x+y by omega] at he
          rw [c.pow] at hh
          have ha := Nat.mul_le_mul_right (a (x+y-2^r)) c.positive
          rw [one_mul] at ha
          omega
      · intro h
        have hh := (ih hxl hyl).2 (by omega)
        have he := c.mono (show x+y-2^r ≤ 2^r by omega)
        rw [← pow_succ',c.pow,pow_succ',add_mul,one_mul]
        have hd := Nat.mul_le_mul_right ((q+1)^r) c.positive
        rw [one_mul] at hd
        rw [c.pow] at hh he
        omega
    · obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ 2^r ∧ y = 2^r+j := ⟨y-2^r,by omega,by omega⟩
      exact c.mixed ih hxl hj
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i ≤ 2^r ∧ x = 2^r+i := ⟨x-2^r,by omega,by omega⟩
      rw [add_comm (2^r+i) y,add_comm (a (2^r+i)) (a y)]
      exact c.mixed ih hyl hi
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i ≤ 2^r ∧ x = 2^r+i := ⟨x-2^r,by omega,by omega⟩
      obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ 2^r ∧ y = 2^r+j := ⟨y-2^r,by omega,by omega⟩
      have hh := c.right ih hi hj
      constructor
      · intro h
        rw [show i+j = 0 by omega,c.zero,add_zero] at hh
        rwa [show 2^r+i+(2^r+j) = 2*2^r by omega]
      · intro _
        rwa [show 2^r+i+(2^r+j)-2*2^r = i+j by omega]

/-- Terminal mass of a complete block, capped at its total mass. -/
def tail (a : ℕ → ℕ) (r t : ℕ) := a (2^r) - a (2^r-t)

theorem Cascade.tail_mono (c : Cascade q a) (ht : s ≤ t) :
    tail a r s ≤ tail a r t := by
  unfold tail
  exact Nat.sub_le_sub_left (c.mono (Nat.sub_le_sub_left ht _)) _

theorem Cascade.window (c : Cascade q a) (hy : y ≤ 2^r) (ht : y ≤ x+t) :
    a y ≤ a x + tail a r t := by
  by_cases he : x ≤ y
  · have hh := ((c.wrap r) hy (show 2^r-t ≤ 2^r by omega))
    by_cases h : t ≤ y
    · have hp := hh.2 (by omega)
      have := c.mono (show y+(2^r-t)-2^r ≤ x by omega)
      unfold tail
      omega
    · have hp := hh.1 (by omega)
      have := c.mono (show y+(2^r-t) ≤ 2^r by omega)
      unfold tail
      omega
  · have := c.mono (show y ≤ x by omega)
    omega

end Finch
