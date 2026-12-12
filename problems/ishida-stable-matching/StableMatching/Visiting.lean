import StableMatching.Rigid
import StableMatching.Blocks

/-!
One proposer s visits every receiver, finishing at its own label.
All other proposers make just their diagonal offers. The resulting
profile minimizes the proposal total and the reachable state count.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (s : Agent n)

structure Visiting : Prop where
  start : ∀ i, i ≠ s → ∀ j, j ≠ i → I.ask (i,i) < I.ask (i,j)
  last : ∀ i, i ≠ s → I.ask (s,i) < I.ask (s,s)
  beats : ∀ i, i ≠ s → I.keep (s,i) < I.keep (i,i)

variable {I s} {X T : History n} {i : Agent n}

namespace Visiting

variable (hv : I.Visiting s)
include hv

theorem first_diag (hi : i ≠ s) : (i,i) ∈ I.first := by
  apply mem_first.mpr
  rintro ⟨⟨j,r⟩,hj,ha⟩
  change j = i at hj
  subst j
  by_cases h : r = i
  · subst r
    exact (lt_irrefl _ ha)
  · exact not_le_of_gt (hv.start i hi r h) ha.le

theorem diagonal (hx : I.Reach X) : ∀ e ∈ X, e.1 ≠ s → e.1 = e.2 := by
  induction hx with
  | start => simp
  | @step X e hx fresh can ih =>
    intro a ha hne
    rcases mem_insert.mp ha with rfl | ha
    · by_contra hn
      have hprev : I.Earlier (a.1,a.1) a := ⟨rfl,hv.start a.1 hne a.2 (Ne.symm hn)⟩
      obtain ⟨_,g,hg,hge,hb⟩ := can _ hprev
      change g.2 = a.1 at hge
      by_cases hgs : g.1 = s
      · have heq : g = (s,a.1) := Prod.ext hgs hge
        rw [heq] at hb
        exact not_le_of_gt (hv.beats a.1 hne) hb.le
      have heq : g = (a.1,a.1) := Prod.ext ((ih _ hg hgs).trans hge) hge
      rw [heq] at hb
      exact lt_irrefl _ hb
    · exact ih _ ha hne

theorem all_visits (ht : I.Terminal T) (r : Agent n) : (s,r) ∈ T := by
  obtain ⟨⟨p,q⟩,hp,he⟩ := ht.row s
  change p = s at he
  subst p
  have hq : q = s := by
    by_contra hn
    exact (mem_held.mp hp).2 ⟨(q,q),ht.first_subset (hv.first_diag hn),rfl,hv.beats q hn⟩
  subst q
  by_cases hr : r = s
  · subst r
    exact held_subset hp
  exact (ht.reach.previous (held_subset hp) (s,r) ⟨rfl,hv.last r hr⟩).1

theorem prime (ht : I.Terminal T) : I.DoublyPrime := by
  apply doublyPrime_iff.mpr
  apply ht.prime_iff.mpr
  intro S hs hu sep
  obtain ⟨p,hp⟩ := hs
  have hall (i : Agent n) : (i,i) ∈ T := by
    by_cases h : i = s
    · subst i
      exact hv.all_visits ht s
    exact ht.first_subset (hv.first_diag h)
  have hstar : s ∈ S := sep _ (hall p) _ (hv.all_visits ht p) rfl hp
  apply hu
  exact eq_univ_of_forall (fun i => sep _ (hv.all_visits ht i) _ (hall i) rfl hstar)

theorem total (ht : I.Terminal T) : T.card = 2*n-1 := by
  let D := (univ.erase s).image (fun i => (i,i))
  let V := univ.image (fun i : Agent n => (s,i))
  have he : T = D ∪ V := by
    apply Subset.antisymm
    · intro e he
      by_cases h : e.1 = s
      · exact mem_union_right _ (mem_image.mpr ⟨e.2,mem_univ _,Prod.ext h.symm rfl⟩)
      exact mem_union_left _ (mem_image.mpr
        ⟨e.1,mem_erase.mpr ⟨h,mem_univ _⟩,Prod.ext rfl (hv.diagonal ht.reach e he h)⟩)
    · apply union_subset
      · intro e he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact ht.first_subset (hv.first_diag (mem_erase.mp hi).1)
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact hv.all_visits ht i
  have hdis : Disjoint D V := by
    apply disjoint_left.mpr
    intro e hd hv'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨j,_,he⟩ := mem_image.mp hv'
    exact (mem_erase.mp hi).1 (congrArg Prod.fst he.symm)
  have hc : D.card = n-1 := by
    rw [show D = (univ.erase s).image (fun i => (i,i)) by rfl,
      card_image_of_injective _ (fun i j h => congrArg Prod.fst h),
      card_erase_of_mem (mem_univ _)]
    simp
  have hc' : V.card = n := by
    unfold V
    rw [card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
    simp
  rw [he,card_union_of_disjoint hdis,hc,hc']
  have := s.isLt
  omega

theorem destinations (hn : 2 ≤ n) : (I.first.image Prod.snd).card = n-1 := by
  have he : I.first.image Prod.snd = univ.erase s := by
    ext r
    constructor
    · intro hr
      obtain ⟨⟨p,q⟩,hp,hq⟩ := mem_image.mp hr
      change q = r at hq
      subst q
      have hn' : r ≠ s := by
        intro h
        subst r
        by_cases hps : p = s
        · subst p
          have hne : (univ.erase s).Nonempty := by
            apply card_pos.mp
            rw [card_erase_of_mem (mem_univ _)]
            simpa using (show 0 < n-1 by omega)
          obtain ⟨i,hi⟩ := hne
          exact mem_first.mp hp ⟨(s,i),rfl,hv.last i (mem_erase.mp hi).1⟩
        exact hps (congrArg Prod.snd (first_unique (hv.first_diag hps) hp rfl))
      exact mem_erase.mpr ⟨hn',mem_univ _⟩
    · intro hr
      exact mem_image.mpr ⟨(r,r),hv.first_diag (mem_erase.mp hr).1,rfl⟩
  rw [he,card_erase_of_mem (mem_univ _)]
  simp

theorem optimum (hn : 2 ≤ n) :
    ∃ T, I.DoublyPrime ∧ I.Terminal T ∧ T.card = 2*n-1 ∧
      I.states.card = 3*2^(n-1)-1 := by
  obtain ⟨T,ht⟩ := I.terminal_exists
  have hp := hv.prime ht
  have hq := hv.total ht
  have hd := hv.destinations hn
  refine ⟨T,hp,ht,hq,?_⟩
  have hs := ht.sparse hp.2 hn hq hd
  rw [hs.optimal hd ht,bound_eq_frontier (by omega) hq.ge,hq]
  simp [frontier]

end Visiting
end StableMatching.Market
