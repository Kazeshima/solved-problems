import PoweredCatalan.RightMinima

/-! Distinct entries, repetitions and the last coordinate. -/

namespace PoweredCatalan
open Op Finset
variable {s : Trace} {w : Word} {o : Op}

def rep (w : Word) : ℕ := w.length - w.toFinset.card

def baseSet (w : Word) : Finset ℕ :=
  insert 0 (((down w).toFinset.erase 0).image Nat.succ)

theorem mem_baseSet {i : ℕ} : i ∈ baseSet w ↔ i = 0 ∨ (i ≠ 1 ∧ i ∈ w) := by
  cases i with
  | zero => simp [baseSet]
  | succ i =>
    cases i with
    | zero => simp [baseSet]
    | succ i => simp [baseSet,mem_down (Nat.succ_pos i)]

theorem base_card (hw : 0 ∈ down w) : (baseSet w).card = (down w).toFinset.card := by
  rw [baseSet,card_insert_of_not_mem (by simp),card_image_of_injective _ Nat.succ_injective]
  exact card_erase_add_one (List.mem_toFinset.mpr hw)

theorem all_entries (w : Word) : (0::w).toFinset =
    if 1 ∈ mask w then insert 1 (baseSet w) else baseSet w := by
  ext i
  simp only [mem_mask_one]
  by_cases hi : i = 1
  · subst i; split <;> simp_all [mem_baseSet]
  · split <;> simp [mem_baseSet,hi]

theorem rep_step (hw : 0 ∈ down w) :
    rep (0::w) = (if 1 ∈ mask w then 0 else 1) + rep (down w) := by
  have hn : 1 ∉ baseSet w := by simp [mem_baseSet]
  have hc := List.toFinset_card_le (down w)
  rw [rep,rep,all_entries,List.length_cons,← down_len]
  split <;> simp only [card_insert_of_not_mem hn,base_card hw] <;> omega

theorem unroll_rep (hs : Walk 1 s) : rep (unroll s) = adds s := by
  induction s with
  | nil => simp [rep,unroll,adds,total]
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
    have hh : 0 ∈ down (suffix s o) := by rw [hd]; exact unroll_has_zero _
    change rep (0::suffix s o) = _
    rw [rep_step hh,hd,hm,ih hs.1]
    cases o <;> simp [ones_stencil,adds,total,births]

/-- Number of steps from the first tick in chronological order through
the end, inclusive, or zero if there was no tick. -/
def age : Trace → ℕ
  | [] => 0
  | (_,o)::s => if age s = 0 then tick o else age s + 1

theorem end_step (w : Word) :
    w.getLastD 0 = if (down w).getLastD 0 = 0 then
    (mask w).getLastD 0 else (down w).getLastD 0 + 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w y _ =>
    rw [down,List.map_append,List.map_singleton,last_append,last_append]
    change y = if y.pred = 0 then (mask (w ++ [y])).getLastD 0 else y.pred + 1
    by_cases hn : y ≤ 1
    · have he : y.pred = 0 := by rw [Nat.pred_eq_sub_one]; omega
      rw [if_pos he,mask,List.filter_append,show [y].filter (· ≤ 1) = [y] by simp [hn],
        last_append]
      rfl
    · rw [Nat.pred_eq_sub_one]
      split <;> omega

theorem unroll_age (hs : Walk 1 s) : (unroll s).getLastD 0 = age s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
    change (0::suffix s o).getLastD 0 = _
    rw [List.getLastD_cons,end_step,hd,hm,stencil_last,ih hs.1,age]

end PoweredCatalan
