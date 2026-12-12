import LastEntry.SuffixStats

/-! A recurrence on the joint distribution for vincular avoidance. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

variable {s : Word} (i n : ℕ) (f : Test)

theorem grown_column (ha : Above 0 s) :
    ∑ p ∈ ledge 1 i, stat f (p++raised s) =
      zeroEnd i (liftTest f (lastSeen 0 s) (1+rmin s) (positive s)) := by
  let d := lastSeen 0 s
  let j := 1+rmin s
  let u := f (nextDigit d 0) j (update (positive s) 0)
  let v := f (nextDigit d 1) (j+1) (update (positive s) 1)
  rw [break_ledge]
  change _ = zeroEnd i (stay u + promote v)
  rw [zero_linear,← zero_step,← one_step,zeroEnd,oneEnd,show 1+(i+1) = 2+i by omega]
  congr 1
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hl,he⟩ := mem_ends.mp hp
    obtain ⟨hl,hb,_⟩ := mem_vinc.mp hl
    have hz := first_zero (by intro h; simp [h] at hl; omega) hb
    exact grown_stat hz he (by decide) ha f
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hl,he⟩ := mem_ends.mp hp
    obtain ⟨hl,hb,_⟩ := mem_vinc.mp hl
    have hz := first_zero (by intro h; simp [h] at hl; omega) hb
    exact grown_stat hz he (by decide) ha f

theorem base_column (ha : Above 0 s) :
    ∑ p ∈ ledge 0 i, stat f (p++s) =
      zeroEnd i (f (lastSeen 0 s) (1+rmin s) (positive s)) := by
  rw [zeroEnd,← ground_ledge]
  apply sum_congr rfl
  intro p hp
  exact base_stat (has_zero hp) (Nat.eq_zero_of_le_zero (mem_ledge.mp hp).2.2.2) ha f

theorem vinc_step :
    ∑ w ∈ vinc (n+2), stat f w = ∑ w ∈ vinc (n+1), stat (liftTest f) w := by
  rw [show n+2 = 1+1+n by omega,show n+1 = 0+1+n by omega,low_sum,low_sum]
  apply sum_congr rfl
  intro k hk
  rw [← raised_image,sum_comm,sum_image (fun _ _ _ _ h => raised_inj h)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have ha := (mem_upper.mp ht).2.2.1
  rw [grown_column _ _ ha,base_column _ _ ha]

end LastEntry
