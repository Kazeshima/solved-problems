import LocalConvex.Row

/-! Uniform oscillation bounds when the variable approaches one. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {k i : ℕ} {q : ℝ}

/-- Two neighbouring recurrence equations are incompatible with seven
consecutive terms of one strict sign once their weights exceed one half. -/
theorem no_seven (hk : k ≤ 2) (hk' : 1 ≤ k)
    (hq : 0 < q) (h : q < 1) (hi : 1 ≤ i) (hp : 1/2 < q^(i+k+3))
    (ε : ℝ) (hε : ∀ j, i ≤ j → j ≤ i+6 → 0 < ε * row k q j) : False := by
  let u := fun j => ε * row k q j
  have ha : |q| < 1 := by rw [abs_of_pos hq]; exact h
  have hu : ∀ j, i ≤ j → u j = u (j+1) - q^(j+k+2)*u (j+k+1) := by
    intro j hj
    unfold u
    rw [row_rec ha k (show 1 ≤ j by omega)]
    ring
  have hm : ∀ j, i+2 ≤ j → j ≤ i+3 → u j < u (j+1) := by
    intro j hj hj'
    rw [hu j (by omega)]
    exact sub_lt_self _ (mul_pos (pow_pos hq _) (hε _ (by omega) (by omega)))
  have ht := hm (i+2) (by omega) (by omega)
  have ht' := ht.trans (hm (i+3) (by omega) (by omega))
  have hl : u (i+2) ≤ u (i+k+1) ∧ u (i+2) ≤ u (i+1+k+1) := by
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · exact ⟨le_rfl,ht.le⟩
    · exact ⟨ht.le,ht'.le⟩
  have hu₂ : 0 < u (i+2) := hε _ (by omega) (by omega)
  have hp₁ := hp.trans_le (pow_le_pow_of_le_one hq.le h.le (show i+k+2 ≤ i+k+3 by omega))
  have hp₂ : 1/2 < q^(i+1+k+2) := by rwa [show i+1+k+2 = i+k+3 by omega]
  have h₁ := (mul_lt_mul_of_pos_right hp₁ hu₂).trans_le
    (mul_le_mul_of_nonneg_left hl.1 (pow_pos hq _).le)
  have h₂ := (mul_lt_mul_of_pos_right hp₂ hu₂).trans_le
    (mul_le_mul_of_nonneg_left hl.2 (pow_pos hq _).le)
  have hu₀ : 0 < u i := hε i le_rfl (by omega)
  linarith [hu i le_rfl,hu (i+1) (by omega)]

theorem both_signs (hk : k ≤ 2) (hk' : 1 ≤ k)
    (hq : 0 < q) (h : q < 1) (hi : 1 ≤ i) (hp : 1/2 < q^(i+k+4)) :
    (∃ j, i ≤ j ∧ j ≤ i+8 ∧ 0 < row k q j) ∧
    (∃ j, i ≤ j ∧ j ≤ i+8 ∧ row k q j < 0) := by
  have hp' : 1/2 < q^(i+1+k+3) := by rwa [show i+1+k+3 = i+k+4 by omega]
  have ht : ∀ j, i+1 ≤ j → j ≤ i+1+6 → row k q j = 0 →
      row k q (j-1)*row k q (j+1) < 0 := by
    intro j hj hj' hz
    have hh := row_trio hk hk' hq h (j-1)
    rw [show j-1+2=j+1 by omega,show j-1+1=j by omega,hz] at hh
    exact hh.zero
  constructor
  · by_contra! hn
    apply no_seven hk hk' hq h (show 1 ≤ i+1 by omega) hp' (-1)
    intro j hj hj'
    have hne : row k q j ≠ 0 := fun hz =>
      not_le.mpr (ht j hj hj' hz) (mul_nonneg_of_nonpos_of_nonpos
        (hn _ (by omega) (by omega)) (hn _ (by omega) (by omega)))
    have hh := lt_of_le_of_ne (hn j (by omega) (by omega)) hne
    simpa using hh
  · by_contra! hn
    apply no_seven hk hk' hq h (show 1 ≤ i+1 by omega) hp' 1
    intro j hj hj'
    have hne : row k q j ≠ 0 := fun hz =>
      not_le.mpr (ht j hj hj' hz) (mul_nonneg
        (hn _ (by omega) (by omega)) (hn _ (by omega) (by omega)))
    simpa using lt_of_le_of_ne (hn j (by omega) (by omega)) hne.symm

theorem many_changes (hk : k ≤ 2) (hk' : 1 ≤ k)
    (hq : 0 < q) (h : q < 1) (m : ℕ) (hp : 1/2 < q^(18*m+10)) :
    m ≤ changes (row k q) (18*m+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have pow_half : ∀ j, j ≤ 18*(m+1)+10 → 1/2 < q^j :=
      fun j hj => hp.trans_le (pow_le_pow_of_le_one hq.le h.le hj)
    have h₀ := ih (pow_half _ (by omega))
    obtain ⟨a,ha,ha',ha''⟩ := (both_signs hk hk' hq h
      (show 1 ≤ 18*m+1 by omega) (pow_half _ (by omega))).1
    obtain ⟨b,hb,hb',hb''⟩ := (both_signs hk hk' hq h
      (show 1 ≤ 18*m+10 by omega) (pow_half _ (by omega))).2
    exact ((h₀.trans (changes_mono (row k q) ha)).trans_lt
      (changes_large _ (by omega : a < b) ha'' hb''.le)).trans_le
        (changes_mono _ (by omega))

end
end LocalConvex
