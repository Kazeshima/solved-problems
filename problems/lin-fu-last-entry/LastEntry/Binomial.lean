import LastEntry.EndWeights

/-! The two binomial recursions for terminal zero and terminal one. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

def binom (n : ℕ) (g : Col) := ∑ i ∈ range (n+1), (n.choose i : ℤ) * g i

variable (n : ℕ) (u : Col)

theorem binom_step :
    binom (n+1) u = binom n (fun i => u i + u (i+1)) := by
  have he : binom n u = u 0 +
      ∑ i ∈ range (n+1), (n.choose (i+1) : ℤ) * u (i+1) := by
    conv_rhs => rhs; rw [sum_range_succ]
    rw [binom,sum_range_succ']
    simp [Nat.choose_succ_self,add_comm]
  have hg : binom n (fun i => u i + u (i+1)) =
      binom n u + binom n (fun i => u (i+1)) := by
    simp [binom,mul_add,sum_add_distrib]
  rw [hg,he]
  conv_lhs => rw [binom,sum_range_succ']
  simp [binom,Nat.choose_succ_succ,add_mul,sum_add_distrib]
  ring

theorem binom_congr {f g : Col} (h : ∀ i ≤ n, f i = g i) : binom n f = binom n g := by
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem zero_linear (v : Col) : zeroEnd n (u+v) = zeroEnd n u + zeroEnd n v := by
  simp [zeroEnd,sum_add_distrib]

theorem vinc_one : vinc 1 = {[0]} := by
  ext w
  rw [mem_vinc,mem_singleton]
  constructor
  · rintro ⟨hl,hb,_⟩
    cases w with
    | nil => contradiction
    | cons a w =>
      rw [List.length_cons,Nat.succ.injEq,List.length_eq_zero_iff] at hl
      rw [hb.head,hl]
  · rintro rfl; exact ⟨rfl,⟨le_rfl,trivial⟩,trivial⟩

theorem zero_base : zeroEnd 0 u = u 0 := by
  have he : endsAt 0 (1+0) = {[0]} := by
    rw [endsAt,Nat.add_zero,vinc_one,filter_singleton,if_pos (show [0].getLastD 0 = (0:ℕ) by rfl)]
  rw [zeroEnd,he,sum_singleton]
  rfl

theorem one_base : oneEnd 0 u = u 0 := by
  rw [oneEnd,ends_sum 1 1 (by decide),vinc_one,sum_singleton,if_pos]
  · rfl
  · simp [No120]

theorem zero_binom :
    zeroEnd (n+1) u = binom n (fun i => zeroEnd i (front u)) := by
  rw [zeroEnd,← Nat.add_assoc]
  have hh := end_recur 0 n u
  simp only [Nat.zero_add,ground_ledge,if_true] at hh
  exact hh

theorem one_binom :
    oneEnd (n+1) u = binom n (fun i => zeroEnd (i+1) u + oneEnd i u) := by
  rw [oneEnd,← Nat.add_assoc]
  have hh := end_recur 1 n u
  simp only [Nat.one_ne_zero,if_false,Nat.add_zero,break_ledge] at hh
  rw [hh]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [zeroEnd,show 1+(i+1) = 2+i by omega]
  rfl

end LastEntry
