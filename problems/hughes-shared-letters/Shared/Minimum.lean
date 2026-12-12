import Shared.Best

/-!
The minimum switch count and the positive slot degree.
The latter is one for an empty inserted source.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem across (h : Same l m) (k : Same m n) : Same l n :=
  ⟨h.word.trans k.word,h.left.trans k.left,h.right.trans k.right⟩

theorem neat_same (hc : Neat m) (h : Same m n) : Neat n := by
  unfold Neat
  rw [← h.left,← h.right]
  exact hc

theorem exists_optimal (a b : Bool) (m : Mask α) : ∃ n, Same m n ∧ Optimal a b n := by
  generalize he : walk a m b = k
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    by_cases h : Optimal a b m
    · exact ⟨m,same_refl m,h⟩
    apply Classical.byContradiction
    intro hn
    apply h
    intro n hs
    apply Nat.le_of_not_gt
    intro ht
    obtain ⟨p,hp,ho⟩ := ih (walk a n b) (by omega) n rfl
    exact hn ⟨p,across hs hp,ho⟩

noncomputable def minWalk (a b : Bool) (m : Mask α) :=
  walk a (Classical.choose (exists_optimal a b m)) b

theorem realizes (a b : Bool) (m : Mask α) :
    ∃ n, Same m n ∧ Optimal a b n ∧ minWalk a b m = walk a n b :=
  let ht := Classical.choose_spec (exists_optimal a b m)
  ⟨_,ht.1,ht.2,rfl⟩

theorem min_le (h : Same m n) (a b : Bool) : minWalk a b m ≤ walk a n b := by
  obtain ⟨p,hp,k,he⟩ := realizes a b m
  rw [he]
  exact k n (across hp.symm h)

theorem min_eq (h : Same m n) (ho : Optimal a b n) : minWalk a b m = walk a n b := by
  obtain ⟨p,hp,k,he⟩ := realizes a b m
  rw [he]
  exact Nat.le_antisymm (k _ (across hp.symm h)) (ho _ (across h.symm hp))

theorem min_same (h : Same m n) (a b : Bool) : minWalk a b m = minWalk a b n := by
  obtain ⟨p,hp,k,he⟩ := realizes a b n
  exact (min_eq (across h hp) k).trans he.symm

theorem optimal_iff : Optimal a b m ↔ minWalk a b m = walk a m b := by
  refine ⟨min_eq (same_refl m),?_⟩
  intro he n hn
  rw [← he]
  exact min_le hn a b

noncomputable def score (m : Mask α) := minWalk false false m / 2
noncomputable def degree (m : Mask α) := max 1 (score m)

theorem score_eq (h : Same m n) (ho : Best n) : score m = starts false n := by
  unfold score
  rw [min_eq h ho,walk_cost,ch_rfl]
  omega

theorem score_doubled (m : Mask α) : minWalk false false m = 2 * score m := by
  obtain ⟨n,hs,ho,he⟩ := realizes false false m
  rw [score_eq hs ho,he,walk_cost,ch_rfl,Nat.add_zero]

theorem score_le (m : Mask α) : score m ≤ starts false m := by
  have := min_le (same_refl m) false false
  rw [score_doubled,walk_cost,ch_rfl] at this
  omega

theorem degree_eq (h : Same m n) (ho : Best n) :
    degree m = max 1 (starts false n) := by
  rw [degree,score_eq h ho]

theorem degree_pos (m : Mask α) : 0 < degree m := by unfold degree; omega

theorem degree_exact (m : Mask α) : Exact (degree m) (ins m) (base m) (showWord m) := by
  obtain ⟨n,hs,ho,_⟩ := realizes false false m
  rw [degree_eq hs ho]
  refine ⟨by omega,?_,?_⟩
  · have hh := mask_insert n
    rw [← hs.left,← hs.right,← hs.word] at hh
    by_cases he : starts false n = 0
    · rw [he] at hh ⊢
      have hh' : ∀ {s t z : List α}, Insert 0 s t z → Insert 1 s t z := by
        intro s t z ha
        cases ha
        simpa using one [] t []
      exact hh' hh
    · rwa [Nat.max_eq_right (by omega)]
  · intro j hj hw
    obtain ⟨p,hp,hq,hr,ht⟩ := insert_mask hw
    have hk := ho p (across hs.symm ⟨hr.symm,hp.symm,hq.symm⟩)
    rw [walk_cost,walk_cost] at hk
    omega

theorem degree_unique {k : Nat} (h : Exact k (ins m) (base m) (showWord m)) : degree m = k :=
  Nat.le_antisymm ((degree_exact m).2.2 k h.1 h.2.1)
    (h.2.2 _ (degree_pos m) (degree_exact m).2.1)

theorem degree_same (h : Same m n) : degree m = degree n := by
  unfold degree score
  rw [min_same h]

end Hughes.Gap.Shared
