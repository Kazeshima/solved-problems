import StableMatching.Core

/-!
The lower bound uses a replay argument. A later proposal needs earlier
proposals by its own sender and just one witness to the rejection of
its immediate predecessor. Replaying a prescribed set of senders thus
requires at most one extra sender per noninitial event.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching

/-- State-count bound with k proposals after the first proposal of each sender. -/
def bound (n : ℕ) : ℕ → ℕ
  | 0 => 2^n
  | k+1 => bound n k + 2^(n-(k+2))

def frontier (n q : ℕ) : ℕ := 3 * 2^(n-1) - 1 + (q-(2*n-1))

private theorem bound_early (m k : ℕ) (h : k ≤ m) :
    bound (m+1) k + 2^(m-k) = 2^(m+1) + 2^m := by
  induction k with
  | zero => simp [bound]
  | succ k ih =>
    have prev := ih (by omega)
    rw [show m-k = (m-(k+1))+1 by omega, pow_succ] at prev
    rw [bound, show m+1-(k+2) = m-(k+1) by omega]
    omega

theorem bound_late (m k : ℕ) (h : m ≤ k) :
    bound (m+1) k = 3 * 2^m - 1 + (k-m) := by
  induction k, h using Nat.le_induction with
  | base =>
    have := bound_early m m (Nat.le_refl _)
    rw [Nat.sub_self, pow_zero, pow_succ] at this
    omega
  | succ k h ih =>
    rw [bound, ih, show m+1-(k+2) = 0 by omega, pow_zero]
    omega

theorem bound_eq_frontier {n q : ℕ} (hn : 0 < n) (hq : 2*n-1 ≤ q) :
    bound n (q-n) = frontier n q := by
  cases n with
  | zero => omega
  | succ m =>
    rw [bound_late m _ (by omega)]
    unfold frontier
    rw [Nat.add_sub_cancel]
    omega

namespace Market

variable {n : ℕ} {I : Market n} {X Y T : History n} {e : Event n}

private theorem extra_insert (hn : e ∉ X) (he : e ∉ I.first) :
    ((insert e X) \ I.first).card = (X \ I.first).card+1 := by
  have heq : insert e X \ I.first = insert e (X \ I.first) := by
    ext a
    by_cases h : a = e
    · simp [h, he]
    · simp [h]
  rw [heq, card_insert_of_not_mem (by simp [hn])]

private theorem extra_first (he : e ∈ I.first) :
    (insert e X \ I.first) = X \ I.first := by
  ext a
  by_cases h : a = e
  · simp [h, he]
  · simp [h]

/-- At most one extra proposer is required to justify the last step. -/
private theorem witness_set (h : I.Ready X e) (U : Finset (Agent n)) (hp : e.1 ∈ U) :
    ∃ V : Finset (Agent n), U ⊆ V ∧
      V.card ≤ U.card + (if e ∈ I.first then 0 else 1) ∧
      ∀ Y, I.Reach Y → (∀ f ∈ X, f.1 ∈ V → f ∈ Y) → I.Ready Y e := by
  by_cases he : e ∈ I.first
  · exact ⟨U, Subset.refl _, by simp [he], fun _ _ _ => first_ready he⟩
  have hne : ∃ f, I.Earlier f e := by
    by_contra hn
    exact he (mem_first.mpr hn)
  let F : History n := univ.filter (fun f => I.Earlier f e)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf, hmax⟩ := exists_max_image F I.ask
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hfe : I.Earlier f e := (mem_filter.mp hf).2
  obtain ⟨hfX, g, hgX, hgf⟩ := h f hfe
  refine ⟨insert g.1 U, subset_insert _ _, ?_, ?_⟩
  · simpa [he] using card_insert_le g.1 U
  intro Y hy keep b hb
  have hfY : f ∈ Y := keep f hfX (mem_insert_of_mem (hfe.1.symm ▸ hp))
  by_cases hbf : b = f
  · subst b
    exact ⟨hfY, g, keep g hgX (mem_insert_self _ _), hgf⟩
  have hle : I.ask b ≤ I.ask f := hmax b (mem_filter.mpr ⟨mem_univ _, hb⟩)
  have heq : b.1 = f.1 := hb.1.trans hfe.1.symm
  have hlt : I.ask b < I.ask f :=
    lt_of_le_of_ne hle (fun h => hbf (I.ask_inj heq h))
  exact hy.previous hfY b ⟨heq, hlt⟩

/-- Replay the requested senders and their dependencies inside X. -/
theorem replay (h : I.Reach X) (U : Finset (Agent n)) :
    ∃ Y, I.Reach Y ∧ Y ⊆ X ∧ (∀ f ∈ X, f.1 ∈ U → f ∈ Y) ∧
      (U ∪ Y.image Prod.fst).card ≤ U.card + (X \ I.first).card := by
  induction h generalizing U with
  | start => exact ⟨∅, .start, Subset.refl _, by simp, by simp⟩
  | @step X e old fresh can ih =>
    by_cases hp : e.1 ∈ U
    · obtain ⟨V, hUV, hcard, witness⟩ := witness_set can U hp
      obtain ⟨Y, hy, sub, keep, size⟩ := ih V
      have hnew := hy.step (fun h => fresh (sub h)) (witness Y hy keep)
      refine ⟨insert e Y, hnew, insert_subset_insert e sub, ?_, ?_⟩
      · intro f hf hU
        rcases mem_insert.mp hf with rfl | hf
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (keep f hf (hUV hU))
      · have hsmall : U ∪ (insert e Y).image Prod.fst ⊆ V ∪ Y.image Prod.fst := by
          rw [image_insert]
          intro p h
          rcases mem_union.mp h with h | h
          · exact mem_union_left _ (hUV h)
          rcases mem_insert.mp h with rfl | h
          · exact mem_union_left _ (hUV hp)
          · exact mem_union_right _ h
        have := card_le_card hsmall
        by_cases he : e ∈ I.first
        · rw [extra_first he]
          rw [if_pos he] at hcard
          omega
        · rw [extra_insert fresh he]
          rw [if_neg he] at hcard
          omega
    · obtain ⟨Y, hy, sub, keep, size⟩ := ih U
      refine ⟨Y, hy, sub.trans (subset_insert _ _), ?_, ?_⟩
      · intro f hf hU
        rcases mem_insert.mp hf with rfl | hf
        · contradiction
        · exact keep f hf hU
      · exact le_trans size (Nat.add_le_add_left
          (card_le_card (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))) _)

private theorem free_first (h : I.Reach X) (he : e ∈ X) :
    ∃ Y, I.Reach Y ∧ Y ⊆ X ∧ e ∈ Y ∧
      n - ((X \ I.first).card+1) ≤ (I.first \ Y).card := by
  obtain ⟨Y, hy, sub, keep, size⟩ := replay h {e.1}
  refine ⟨Y, hy, sub, keep e he (mem_singleton_self _), ?_⟩
  have hsmall : (I.first ∩ Y).card ≤ ({e.1} ∪ Y.image Prod.fst).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mp ha).2)
    · exact fun _ ha _ hb hp => first_unique (mem_inter.mp ha).1 (mem_inter.mp hb).1 hp
  have hu : I.first ⊆ (I.first ∩ Y) ∪ (I.first \ Y) := by
    intro a ha
    by_cases hy : a ∈ Y
    · exact mem_union_left _ (mem_inter.mpr ⟨ha, hy⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, hy⟩)
  have := le_trans (card_le_card hu) (card_union_le _ _)
  rw [first_card] at this
  rw [card_singleton] at size
  omega

/-- Each subset of the unused first proposals gives a distinct new state. -/
theorem layer_lower (h : I.Reach X) (fresh : e ∉ X) (can : I.Ready X e) (he : e ∉ I.first) :
    (I.box X).card + 2^(n-((X \ I.first).card+2)) ≤ (I.box (insert e X)).card := by
  obtain ⟨Y, hy, sub, hey, hfree⟩ := free_first (h.step fresh can) (mem_insert_self _ _)
  rw [extra_insert fresh he, Nat.add_assoc, show (1:ℕ)+1=2 by rfl] at hfree
  have hbox : I.box X ⊆ I.box (insert e X) := by
    intro Z hz
    obtain ⟨hsub, hreach⟩ := mem_box.mp hz
    exact mem_box.mpr ⟨hsub.trans (union_subset_union (Subset.refl _) (subset_insert _ _)), hreach⟩
  have hcount : ((I.first \ Y).powerset).card ≤ (I.box (insert e X) \ I.box X).card := by
    apply card_le_card_of_injOn (fun F => Y ∪ F)
    · intro F hF
      have hF' := mem_powerset.mp hF
      have hf : F ⊆ I.first := hF'.trans sdiff_subset
      refine mem_sdiff.mpr ⟨mem_box.mpr ⟨?_, hy.union (first_reach hf)⟩, ?_⟩
      · exact union_subset (sub.trans subset_union_right) (hf.trans subset_union_left)
      · intro g
        have := (mem_box.mp g).1 (mem_union_left F hey)
        exact (mem_union.mp this).elim he fresh
    · intro F hF G hG hEq
      have hcancel : ∀ F ∈ (I.first \ Y).powerset, (Y ∪ F) \ Y = F := by
        intro F hF
        ext a
        simp only [mem_sdiff, mem_union]
        have hx : a ∈ F → a ∉ Y := fun ha => (mem_sdiff.mp ((mem_powerset.mp hF) ha)).2
        tauto
      exact (hcancel F hF).symm.trans ((congrArg (fun Z => Z \ Y) hEq).trans (hcancel G hG))
  rw [card_powerset] at hcount
  have hsum := card_sdiff_add_card_eq_card hbox
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hfree
  omega

theorem box_lower (h : I.Reach X) :
    bound n (X \ I.first).card ≤ (I.box X).card := by
  induction h with
  | start =>
    have he : I.box ∅ = I.first.powerset := by
      ext Y
      rw [mem_box, union_empty, mem_powerset]
      exact ⟨And.left, fun h => ⟨h, first_reach h⟩⟩
    simp [he, bound]
  | @step X e old fresh can ih =>
    by_cases he : e ∈ I.first
    · have hbox : I.box (insert e X) = I.box X := by
        unfold box
        rw [union_insert, insert_eq_of_mem (mem_union_left _ he)]
      rwa [hbox, extra_first he]
    · rw [extra_insert fresh he, bound]
      exact le_trans (Nat.add_le_add_right ih _) (layer_lower old fresh can he)

theorem Terminal.state_lower (h : I.Terminal T) :
    bound n (T.card-n) ≤ I.states.card := by
  have := box_lower h.reach
  rwa [h.box_eq, card_sdiff h.first_subset, first_card] at this

end Market
end StableMatching
