import StateMaximum.Record

/-!
For each number of holders, the full sequence of factorial moments of
the number of free rows with maximal trial count has a binomial bound.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {H G S : Finset (Agent n)} {X Y : History n}

theorem Record.holders_unique (hx : I.Record S H X) (hy : I.Record S G Y)
    (hc : H.card = G.card) (hn : (S \ H).Nonempty) (hm : (S \ G).Nonempty) :
    H = G := by
  have hs' : S.Nonempty := by
    obtain ⟨p,hp⟩ := hn
    exact ⟨p,(mem_sdiff.mp hp).1⟩
  obtain ⟨e,he,hu⟩ := I.single_offer hs'
  have hs : e.1 ∈ S := by rw [← I.run_holders S]; exact mem_image_of_mem _ he
  have hnx := hx.last_free hn he hu
  have hny := hy.last_free hm he hu
  have hrow : X.filter (fun f => f.1 = e.1) = Y.filter (fun f => f.1 = e.1) := by
    ext f
    rw [mem_filter,mem_filter,hx.reach.mem_iff_position,hy.reach.mem_iff_position]
    by_cases h : f.1 = e.1
    · simp [h,hx.full _ hs hnx,hy.full _ hs hny,hc]
    · simp [h]
  have hw : X.image Prod.snd = Y.image Prod.snd := by
    rw [← hx.row_eq hs hnx,← hy.row_eq hs hny,hrow]
  exact hx.owners_eq.symm.trans ((congrArg (I.owners S) hw).trans hy.owners_eq)

variable (I)

/-- Among all h-holder sets, the number of ways to select j exceptional
free senders is at most the number of sets of size h+j. -/
theorem exceptional_moments (h j : ℕ) :
    (∑ H ∈ powersetCard h univ, (I.exceptional H).card.choose j) ≤ n.choose (h+j) := by
  by_cases hj : j = 0
  · simp [hj,card_powersetCard]
  let R := (powersetCard h univ).sigma fun H => powersetCard j (I.exceptional H)
  let f : (Σ _ : Finset (Agent n), Finset (Agent n)) → Finset (Agent n) :=
    fun a => a.1 ∪ a.2
  have hr : ∀ a ∈ R, a.1.card = h ∧ (f a).card = h+j ∧ f a \ a.1 = a.2 ∧
      (f a \ a.1).Nonempty ∧ ∃ Y, I.Record (f a) a.1 Y := by
    intro a ha
    obtain ⟨hh,he⟩ := mem_sigma.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hh' := (mem_powersetCard.mp hh).2
    have hn : ∀ p ∈ a.2, p ∉ a.1 :=
      fun p hp => (mem_sdiff.mp (mem_filter.mp (hs hp)).1).2
    have hd : Disjoint a.1 a.2 := disjoint_left.mpr fun p hp h => hn p h hp
    have heq : f a \ a.1 = a.2 := by
      ext p
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,hn _ h⟩⟩
    refine ⟨hh',?_,heq,?_,I.record_exists hs⟩
    · simp [f,card_union_of_disjoint hd,hh',hc]
    · rw [heq,← card_pos,hc]
      omega
  have he : R.card ≤ (powersetCard (h+j) (univ : Finset (Agent n))).card := by
    apply card_le_card_of_injOn f
    · exact fun a ha => mem_powersetCard.mpr ⟨subset_univ _,(hr a ha).2.1⟩
    · intro a ha b hb hab
      obtain ⟨hac,_,hae,han,X,hx⟩ := hr a ha
      obtain ⟨hbc,_,hbe,hbn,Y,hy⟩ := hr b hb
      rw [← hab] at hbe hbn hy
      have hh := hx.holders_unique hy (hac.trans hbc.symm) han hbn
      rw [hh] at hae
      have hk := hae.symm.trans hbe
      cases a
      cases b
      exact Sigma.ext hh (heq_of_eq hk)
  simpa [R,card_sigma,card_powersetCard] using he

end StableMatching.Market
