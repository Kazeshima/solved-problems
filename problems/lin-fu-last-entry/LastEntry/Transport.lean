import LastEntry.VincStep

/-! No110 has the same recursion, from the elementary growth histories.
Consequently all tests of the statistics agree. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

theorem tick_test (k : ℕ) (u : ℕ → Col) :
    ∑ o ∈ choices (k+1), u (tick o) (act (k+1) o - 1) =
      stay (u 0) k + promote (u 1) k := by
  change _ = quiet 1 1 (u 0) k + (fast 1 1 1 (u 1) k - quiet 1 1 (u 1) k)
  rw [← advance_mute 1,← advance_high,← advance_mute 1,
    advance,advance,advance,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro o _
  have hh : fee 1 1 1 false o = 1 := by simp [fee]
  rcases Nat.eq_zero_or_pos (tick o) with he|he
  · simp [mute,he,hh]
  · have := tick_small o
    simp [mute,show tick o = 1 by omega,hh]

variable {s : Trace} (f : Test)

theorem inv_column (hs : Walk 1 s) :
    ∑ o ∈ choices (width 1 s), stat f (unroll ((0,o)::s)) =
      stat (liftTest f) (unroll s) := by
  let d := (unroll s).getLastD 0
  let j := rmin (unroll s)
  let u := fun c => f (nextDigit d c) (j+c) (update (positive (unroll s)) c)
  let k := width 1 s - 1
  have hw : width 1 s = k+1 := (Nat.sub_add_cancel (width_pos (.inl (by decide)))).symm
  trans ∑ o ∈ choices (width 1 s), u (tick o) (act (width 1 s) o - 1)
  · apply sum_congr rfl
    intro o ho
    have hh : Walk 1 ((0,o)::s) := ⟨hs,mem_choices.mp ho⟩
    rw [stat,unroll_end hs (mem_choices.mp ho),unroll_rmin hh,
      unroll_values hs (mem_choices.mp ho),height,unroll_zero hh,width]
    have hj : 1 + ticks ((0,o)::s) = j + tick o := by
      simp only [j,unroll_rmin hs,ticks,total]
      omega
    rw [hj]
  · rw [hw,tick_test,stat,height,unroll_zero hs]
    rfl

theorem inv_step (n : ℕ) :
    ∑ w ∈ inversions (n+2), stat f w = ∑ w ∈ inversions (n+1), stat (liftTest f) w := by
  let a := List.range n
  have ha : a.length = n := List.length_range
  have hp := unroll_image (0::a)
  have he := unroll_image a
  rw [List.length_cons,ha] at hp
  rw [ha] at he
  rw [← hp,← he,sum_image (unroll_inj _),sum_image (unroll_inj _),step_sum]
  apply sum_congr rfl
  intro s hs
  exact inv_column f (mem_paths.mp hs).2

theorem transport (n : ℕ) :
    ∑ w ∈ vinc (n+1), stat f w = ∑ w ∈ inversions (n+1), stat f w := by
  induction n generalizing f with
  | zero =>
    have he := unroll_image []
    change ({[0]} : Finset Word) = inversions 1 at he
    rw [vinc_one,he]
  | succ n ih =>
    rw [vinc_step,inv_step,ih]

end LastEntry
