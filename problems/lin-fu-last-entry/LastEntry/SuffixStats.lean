import LastEntry.RecordCut

/-! Last letter, strict right-to-left minima, and height on either
side of the change of threshold. -/

namespace LastEntry
open PoweredCatalan

def lastSeen (c : ℕ) (s : Word) := if s = [] then c else s.getLastD 0

variable {x c : ℕ} {u p s : Word}

theorem seen (u s : Word) : (u++s).getLastD 0 = lastSeen (u.getLastD 0) s := by
  cases s with
  | nil => simp [lastSeen]
  | cons a s => rw [final_cons,lastSeen,if_neg (by simp)]

theorem raised_seen (ha : Above 0 s) (c : ℕ) :
    lastSeen c (raised s) = nextDigit (lastSeen 0 s) c := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a _ =>
    have hg := ha a (List.mem_append_right _ (.head _))
    rw [show raised (w++[a]) = raised w ++ [a+1] by simp [raised]]
    simp only [lastSeen,List.append_eq_nil_iff,List.cons_ne_nil,and_false,if_false,
      List.getLastD_concat,nextDigit,if_neg (show a ≠ 0 by omega)]

theorem tall_last (hc : c ≤ 1) (ha : Above c s) (u : Word) :
    tall 1 (u ++ c::s) = c + tall 1 s := by
  induction u with
  | nil =>
    rw [List.nil_append,tall]
    have hh : ∀ i ∈ s, c < i := ha
    split
    · rename_i h; omega
    · rename_i h
      have hg : ¬1 ≤ c := fun hg => h ⟨hg,hh⟩
      omega
  | cons a u ih =>
    rw [List.cons_append,tall,ih,if_neg,zero_add]
    rintro ⟨hl,hh⟩
    have := hh c (List.mem_append_right _ (.head _))
    omega

theorem suffix_rmin (hz : 0 ∈ p) (hc : p.getLastD 0 ≤ 1)
    (ha : Above (p.getLastD 0) s) :
    rmin (p++s) = 1 + rmin s + p.getLastD 0 := by
  have hn : 0 ∉ s := List.count_eq_zero.mp (upper_no_zero ha)
  rw [rmin_zero,rmin_zero,if_pos (List.mem_append_left _ hz),if_neg hn,zero_add]
  induction p using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u c _ =>
    rw [List.getLastD_concat] at hc ha ⊢
    rw [List.append_assoc,List.singleton_append,tall_last hc ha]
    omega

abbrev Test := ℕ → ℕ → Finset ℕ → Col

def stat (f : Test) (w : Word) := f (w.getLastD 0) (rmin w) (positive w) (height w)

def liftTest (f : Test) (d j : ℕ) (r : Finset ℕ) :=
  stay (f (nextDigit d 0) j (update r 0)) + promote (f (nextDigit d 1) (j+1) (update r 1))

theorem base_stat (hz : 0 ∈ p) (he : p.getLastD 0 = 0)
    (ha : Above 0 s) (f : Test) :
    stat f (p++s) = f (lastSeen 0 s) (1+rmin s) (positive s) (height p) := by
  have hn : p ≠ [] := by intro h; simp [h] at hz
  rw [stat,seen,suffix_rmin hz (by omega) (by rwa [he]),
    suffix_values hn (by omega) (by rwa [he]),he,Nat.add_zero,
    height,List.count_append,upper_no_zero ha,Nat.add_zero]
  simp [marked,height]

theorem grown_stat (hz : 0 ∈ p) (he : p.getLastD 0 = c) (hc : c ≤ 1)
    (ha : Above 0 s) (f : Test) :
    stat f (p++raised s) =
      f (nextDigit (lastSeen 0 s) c) (1+rmin s+c) (update (positive s) c) (height p) := by
  have hh : Above (p.getLastD 0) (raised s) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := ha j hj
    omega
  have hn : p ≠ [] := by intro h; simp [h] at hz
  rw [stat,seen,suffix_rmin hz (by omega) hh,raised_rmin,raised_seen ha,
    suffix_values hn (by omega) hh,raised_positive ha,
    height,List.count_append,upper_no_zero hh,Nat.add_zero,he]
  rfl

end LastEntry
