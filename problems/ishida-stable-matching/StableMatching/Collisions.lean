import StableMatching.Prefixes

/-!
Two or more initial losers already rule out the optimal state count.
Either loser can act next, independently giving at least 2^(n−2) states
with exactly one noninitial proposal. Further levels add at least one
state each, so even the minimum at a prescribed total is out of reach.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {T D E : History n} {e : Event n}

private def bucket (I : Market n) (D : History n) :=
  I.states.filter (fun X => X \ I.first = D)

private theorem separate_buckets (I : Market n) (hne : D ≠ E) :
    Disjoint (bucket I D) (bucket I E) := by
  apply disjoint_left.mpr
  intro X hx hy
  exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem initial_bucket (I : Market n) : (bucket I ∅).card = 2^n := by
  have heq : bucket I ∅ = I.first.powerset := by
    ext X
    rw [bucket,mem_filter,sdiff_eq_empty_iff_subset,mem_powerset]
    exact ⟨And.right, fun hs =>
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), first_reach hs⟩,hs⟩⟩
  rw [heq,card_powerset,first_card]

private theorem many_seconds (ht : I.Terminal T) (he : e ∈ I.first \ I.held I.first) :
    ∃ a : Event n, e.1 = a.1 ∧ 2^(n-2) ≤ (bucket I {a}).card := by
  obtain ⟨hef,hen⟩ := mem_sdiff.mp he
  have hr : I.Rejected I.first e := by
    by_contra hn
    exact hen (mem_held.mpr ⟨hef,hn⟩)
  obtain ⟨g,hg,hge⟩ := hr
  have het := ht.first_subset hef
  have hn : e ∉ I.held T := fun h =>
    (mem_held.mp h).2 ⟨g,ht.first_subset hg,hge⟩
  obtain ⟨j,hj,hej⟩ := ht.later het hn
  let L := T.filter (I.Earlier e)
  have hl : j ∈ L := mem_filter.mpr ⟨hj,hej⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image L I.ask ⟨j,hl⟩
  obtain ⟨hat,hea⟩ := mem_filter.mp ha
  have hna : a ∉ I.first := fun h => mem_first.mp h ⟨e,hea⟩
  have only : ∀ b, I.Earlier b a → b = e := by
    intro b hb
    by_contra hne
    have heb := first_earlier hef (hea.1.trans hb.1.symm) (Ne.symm hne)
    have hbt := (ht.reach.previous hat b hb).1
    exact (not_lt_of_ge (hmin b (mem_filter.mpr ⟨hbt,heb⟩))) hb.2
  let P : History n := {e,g}
  have hp : P ⊆ I.first := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hef
    · exact (mem_singleton.mp hb).symm ▸ hg
  have hc : P.card ≤ 2 := by
    have := card_insert_le e ({g} : History n)
    simpa [P] using this
  have hcount : (I.first \ P).powerset.card ≤ (bucket I {a}).card := by
    apply card_le_card_of_injOn (fun X => insert a (P ∪ X))
    · intro X hx
      have hs := mem_powerset.mp hx
      have hsub : P ∪ X ⊆ I.first := union_subset hp (hs.trans sdiff_subset)
      have hstep : I.Reach (insert a (P ∪ X)) := by
        apply (first_reach hsub).step (fun h => hna (hsub h))
        intro b hb
        rw [only b hb]
        exact ⟨mem_union_left _ (by simp [P]),g,mem_union_left _ (by simp [P]),hge⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hstep⟩, ?_⟩
      ext b
      have himp : b ∈ P ∪ X → b ∈ I.first := fun h => hsub h
      rw [mem_sdiff,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hb,hn⟩
        exact hb.resolve_right (fun h => hn (himp h))
      · rintro rfl
        exact ⟨.inl rfl,hna⟩
    · have hback : ∀ X ∈ (I.first \ P).powerset, insert a (P ∪ X) \ insert a P = X := by
        intro X hx
        have hs := mem_powerset.mp hx
        ext b
        have h1 : b ∈ X → b ∉ P := fun h => (mem_sdiff.mp (hs h)).2
        have h2 : b ∈ X → b ≠ a := by
          intro h heq
          exact hna (heq ▸ (mem_sdiff.mp (hs h)).1)
        rw [mem_sdiff,mem_insert,mem_insert,mem_union]
        constructor
        · rintro ⟨hb,hn⟩
          exact (hb.resolve_left (fun h => hn (.inl h))).resolve_left (fun h => hn (.inr h))
        · intro hb
          exact ⟨.inr (.inr hb),fun h => h.elim (h2 hb) (h1 hb)⟩
      intro X hx Y hy heq
      exact (hback X hx).symm.trans ((congrArg (fun Z => Z \ insert a P) heq).trans (hback Y hy))
  rw [card_powerset,card_sdiff hp,first_card] at hcount
  exact ⟨a,hea.1,le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hcount⟩

theorem two_losses (ht : I.Terminal T) (hn : 2 ≤ n)
    (h2 : 2 ≤ (I.first \ I.held I.first).card) : 3 * 2^(n-1) + (T.card-n-1) ≤ I.states.card := by
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp h2
  obtain ⟨a,hea,ha⟩ := many_seconds ht he
  obtain ⟨b,hfb,hb⟩ := many_seconds ht hf
  have hab : a ≠ b := by
    intro h
    subst b
    exact hne (first_unique (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1 (hea.trans hfb.symm))
  have ds : Disjoint (bucket I ∅) (bucket I {a}) := separate_buckets _ (by intro h; have := congrArg card h; simp at this)
  have dt : Disjoint (bucket I ∅ ∪ bucket I {a}) (bucket I {b}) :=
    disjoint_union_left.mpr ⟨separate_buckets _ (by intro h; have := congrArg card h; simp at this),separate_buckets _ (by simp [hab])⟩
  have sub : bucket I ∅ ∪ bucket I {a} ∪ bucket I {b} ⊆ I.states :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  let S := bucket I ∅ ∪ bucket I {a} ∪ bucket I {b}
  have hsmall : ∀ X ∈ S, (X \ I.first).card ≤ 1 := by
    intro X hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with h | h <;> simp [(mem_filter.mp h).2]
    · simp [(mem_filter.mp hx).2]
  let later := fun X : History n => (X \ I.first).card - 2
  have hlarge : range (T.card-n-1) ⊆ (I.states \ S).image later := by
    intro k hk
    have := mem_range.mp hk
    have hle : k+2 ≤ (T \ I.first).card := by
      rw [card_sdiff ht.first_subset,first_card]
      omega
    obtain ⟨X,hx,_,hc⟩ := ht.reach.truncate hle
    have hmem : X ∈ I.states := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hx⟩
    have hn' : X ∉ S := by intro h; have := hsmall X h; omega
    exact mem_image.mpr ⟨X,mem_sdiff.mpr ⟨hmem,hn'⟩,by simp [later,hc]⟩
  have hmore := (card_le_card hlarge).trans card_image_le
  rw [card_range] at hmore
  have hsum : (I.states \ S).card + S.card = I.states.card :=
    card_sdiff_add_card_eq_card sub
  have hcard : S.card = 2^n + (bucket I {a}).card + (bucket I {b}).card := by
    unfold S
    rw [card_union_of_disjoint dt,card_union_of_disjoint ds,initial_bucket]
  have hpow : 2^n = 2^(n-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow' : 2^(n-1) = 2^(n-2)*2 := by
    rw [← pow_succ, show n-2+1=n-1 by omega]
  omega

private theorem bound_cap (hn : 2 ≤ n) (k : ℕ) :
    bound n k < 3*2^(n-1) + (k-1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    rw [Nat.add_sub_cancel]
    by_cases h : m ≤ k
    · rw [bound_late m k h]
      omega
    have hh : ∀ r ≥ k, bound (m+1) k ≤ bound (m+1) r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact le_refl _
      | succ r _ ih =>
        rw [bound]
        exact ih.trans (Nat.le_add_right _ _)
    have := hh m (by omega)
    rw [bound_late m m (le_refl _)] at this
    omega

theorem single_collision (ht : I.Terminal T) (hn : 2 ≤ n)
    (hq : n < T.card) (hmin : I.states.card = bound n (T.card-n)) :
    (I.first.image Prod.snd).card = n-1 := by
  have hlt : (I.first.image Prod.snd).card < n := by
    by_contra h
    have he : I.first.image Prod.snd = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simpa using (le_of_not_gt h)
    have hfirst : I.Terminal I.first := by
      apply (first_reach (I := I) (Subset.refl _)).terminal_of_covered
      intro r
      exact mem_image.mp (show r ∈ I.first.image Prod.snd by rw [he]; exact mem_univ _)
    rw [ht.unique hfirst,first_card] at hq
    omega
  by_contra h
  have h2 : 2 ≤ (I.first \ I.held I.first).card := by
    rw [card_sdiff held_subset,held_size,first_card]
    omega
  have := two_losses ht hn h2
  have cap := bound_cap hn (T.card-n)
  omega

theorem one_collision (ht : I.Terminal T) (hn : 2 ≤ n)
    (hq : 2*n-1 ≤ T.card) (hmin : I.states.card = 3 * 2^(n-1) - 1) :
    (I.first.image Prod.snd).card = n-1 := by
  have := ht.state_lower
  have hb : bound n (T.card-n) = frontier n T.card :=
    bound_eq_frontier (by omega) hq
  unfold frontier at hb
  exact single_collision ht hn (by omega) (by omega)

end StableMatching.Market
