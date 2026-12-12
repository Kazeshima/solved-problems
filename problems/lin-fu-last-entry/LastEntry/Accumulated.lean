import LastEntry.Tally

/-! Compare the two cumulative distributions at every integer cut. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

def permLast (n : ℕ) (w : Word) : ℕ := n - w.getLastD 0
def invLast (w : Word) : ℕ := w.getLastD 0

def invReward (b z y : ℤ) (w : Word) :=
  z ^ maxCount 0 w * y ^ rep w * b ^ rmin w

def belowCut (d : Word → ℕ) (w : Word → ℤ) (m : ℕ) (s : Word) : ℤ :=
  if d s < m then w s else 0

theorem range_numbers (n m : ℕ) :
    lowN m (List.range' 1 n) = min m n ∧ highN m (List.range' 1 n) = n - m := by
  have he : lowN m (List.range' 1 n) = min m n := by
    induction n with
    | zero => simp [lowN]
    | succ n ih =>
      rw [List.range'_concat,one_mul]
      by_cases h : 1+n ≤ m
      · simp only [lowN,List.filter_append,List.length_append] at *
        rw [show List.filter (fun x => decide (x ≤ m)) [1+n] = [1+n] by simp [h],
          List.length_singleton]
        omega
      · rw [(highest (not_le.mp h) _).1,ih]; omega
  have hh := numbers m (List.range' 1 n)
  rw [List.length_range'] at hh
  omega

variable (b z y : ℤ) (n m : ℕ)

theorem invert_tail :
    evalTrace b z y (basis 0) m (List.range' 1 (n+1)) =
      ∑ w ∈ inversions (n+1), belowCut invLast (invReward b z y) m w := by
  have ha : Alphabet (n+2) (List.range' 1 (n+1)) :=
    range_alphabet (by decide) (by omega)
  have he := unroll_image (List.range' 2 n)
  rw [List.length_range'] at he
  rw [tally_closed _ _ _ _ ha,List.range'_succ,closed_cons,
    sum_image (fun _ _ _ _ h => close_injective 1 h),← he,sum_image (unroll_inj _)]
  apply sum_congr rfl
  intro s hs
  obtain ⟨hl,hw⟩ := mem_paths.mp hs
  have hv := unroll_view hw hl
  have h₁ := congrArg View.l hv
  have h₂ := congrArg View.a hv
  have h₃ := congrArg View.b hv
  simp only [hist,invView] at h₁ h₂ h₃
  rw [tally,close_last hw hl,h₁,h₂,h₃]
  simp only [belowCut,invLast,invReward,Nat.succ_le_iff]

theorem perm_tail :
    ∑ w ∈ perms (n+1), belowCut (permLast (n+1)) (reward b z y) m w =
      wanted b z y (n+1-m) (List.range' 1 (n+1)) := by
  have ha : Alphabet (n+2) (List.range' 1 (n+1)) :=
    range_alphabet (by decide) (by omega)
  rw [← perm_table b z y ha,unitS,if_neg (by simp),add_zero,permSum,perms]
  apply sum_congr rfl
  intro w hw
  have hp := (mem_avoiders.mp hw).1
  have hn : w ≠ [] := by
    have hg := hp.length_eq
    rw [List.length_range'] at hg
    intro he; simp [he] at hg
  have hh := ha.2 _ (hp.mem_iff.mp (last_mem hn))
  simp only [belowCut,permLast,chosen,show n+1 - w.getLastD 0 < m ↔ n+1-m < w.getLastD 0 by omega]

theorem cumulative :
    ∑ w ∈ perms (n+1), belowCut (permLast (n+1)) (reward b z y) m w =
      ∑ w ∈ inversions (n+1), belowCut invLast (invReward b z y) m w := by
  rw [perm_tail,← invert_tail,wanted,evalTrace,(range_numbers _ _).1,
    (range_numbers _ _).2,(range_numbers _ _).1,(range_numbers _ _).2]
  rw [show min (n+1-m) (n+1) = n+1-m by omega,
    show n+1-(n+1-m) = min m (n+1) by omega]

theorem exact_value (s : Finset Word) (d : Word → ℕ) (w : Word → ℤ) (i : ℕ) :
    (∑ a ∈ s, belowCut d w (i+1) a) - (∑ a ∈ s, belowCut d w i a) =
      ∑ a ∈ s.filter (fun a => d a = i), w a := by
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro a _
  unfold belowCut
  split_ifs <;> omega

theorem fixed_mass :
    ∑ w ∈ (perms (n+1)).filter (fun w => permLast (n+1) w = m), reward b z y w =
    ∑ w ∈ (inversions (n+1)).filter (fun w => invLast w = m), invReward b z y w := by
  rw [← exact_value,← exact_value,cumulative,cumulative]

end LastEntry
