import StateMaximum.Leading
import StateMaximum.Balance

/-!
A fixed prefix contributes exactly the number of states of its remaining
market. The latter is a balanced market after trimming unused receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {W : Finset (Agent n)}
  {X Y P : History n} {e : Event n}

private theorem suffix_reach (hx : I.Reach X) : (I.defer W).Reach (outside W X) := by
  induction hx with
  | start => simp only [outside,filter_empty]; exact .start
  | @step X e _ hn hr ih =>
    unfold outside at *
    rw [filter_insert]
    split
    · rename_i he
      apply Reach.step ih (fun h => hn (mem_filter.mp h).1)
      intro f hf
      obtain ⟨hfn,hfe⟩ := (I.defer_earlier W he).mp hf
      obtain ⟨hfx,g,hg,hgf⟩ := hr f hfe
      exact ⟨mem_filter.mpr ⟨hfx,hfn⟩,g,mem_filter.mpr ⟨hg,hgf.1.symm ▸ hfn⟩,hgf⟩
    · exact ih

theorem Initial.continuation (hw : I.Initial W) (hx : I.Reach X) :
    outside W X ∈ (I.defer W).limited (I.eligible W (inside W X)) 0 := by
  apply (I.defer W).mem_limited.mpr
  refine ⟨suffix_reach hx,?_,fun _ _ => Nat.zero_le _⟩
  intro p hp
  apply not_lt.mp
  intro h
  obtain ⟨e,he,rfl⟩ := mem_image.mp (pointers_pos.mp h)
  exact hp (hw.outside_eligible hx he)

theorem Initial.suffix_senders (hw : I.Initial W) (hp : I.PrefixRun (fun _ => W.card) P)
    (hy : Y ∈ (I.defer W).limited (I.eligible W P) 0) :
    ∀ e ∈ Y, e.1 ∈ I.eligible W P ∧ e.2 ∉ W := by
  have he : (I.eligible W P).card ≤ Wᶜ.card := by
    rw [hw.eligible_card hp,card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_right (by simpa using card_le_univ (I.inactive (fun _ => W.card) P)) _
  have hx := ((I.defer W).mem_limited.mp hy).1
  have hc := le_trans (card_le_card ((I.defer W).limited_subset hy)) he
  intro e hm
  constructor
  · exact by_contra (fun hn => (not_lt_of_ge (((I.defer W).mem_limited.mp hy).2.1 _ hn))
      (pointers_pos.mpr (mem_image_of_mem _ hm)))
  · exact mem_compl.mp ((I.defer_initial W).position.mp (le_trans (hx.position_le hm)
      (le_trans (hx.pointers_le _) hc)))

private theorem append_suffix (hw : I.Initial W) (hp : I.PrefixRun (fun _ => W.card) P)
    (hy : (I.defer W).Reach Y)
    (hs : ∀ e ∈ Y, e.1 ∈ I.eligible W P ∧ e.2 ∉ W) : I.Reach (P ∪ Y) := by
  induction hy with
  | start => rw [union_empty]; exact hp.1
  | @step Y e _ hn hr ih =>
    obtain ⟨hpe,hen⟩ := hs e (mem_insert_self _ _)
    obtain ⟨hpc,hph⟩ := mem_eligible.mp hpe
    rw [union_insert]
    apply Reach.step (ih (fun a ha => hs a (mem_insert_of_mem ha)))
    · intro he
      rcases mem_union.mp he with hm | hm
      · exact hen ((hw.prefix_iff hp.1).mp hp (mem_image_of_mem _ hm))
      · exact hn hm
    · intro f hf
      by_cases hwf : f.2 ∈ W
      · have hm : f ∈ P := by
          apply hp.1.mem_iff_position.mpr
          rw [hf.1,hpc]
          exact hw.position.mpr hwf
        refine ⟨mem_union_left _ hm,?_⟩
        have hrej : I.Rejected P f := by
          exact by_contra (fun h => hph (mem_image.mpr ⟨f,mem_held.mpr ⟨hm,h⟩,hf.1⟩))
        obtain ⟨g,hg,hgf⟩ := hrej
        exact ⟨g,mem_union_left _ hg,hgf⟩
      · obtain ⟨hfy,g,hg,hgf⟩ := hr f ((I.defer_earlier W hen).mpr ⟨hwf,hf⟩)
        exact ⟨mem_union_right _ hfy,g,mem_union_right _ hg,hgf⟩

private theorem join_suffix (hw : I.Initial W) (hp : I.PrefixRun (fun _ => W.card) P)
    (hy : Y ∈ (I.defer W).limited (I.eligible W P) 0) :
    I.Reach (P ∪ Y) ∧ inside W (P ∪ Y) = P ∧ outside W (P ∪ Y) = Y := by
  have hs := hw.suffix_senders hp hy
  have hpi : ∀ e ∈ P, e.2 ∈ W :=
    fun e he => (hw.prefix_iff hp.1).mp hp (mem_image_of_mem _ he)
  refine ⟨append_suffix hw hp (((I.defer W).mem_limited.mp hy).1) hs,?_,?_⟩
  · ext e
    simp only [inside,mem_filter,mem_union]
    exact ⟨fun h => h.1.elim id (fun hy' => False.elim ((hs e hy').2 h.2)),
      fun h => ⟨.inl h,hpi _ h⟩⟩
  · ext e
    simp only [outside,mem_filter,mem_union]
    exact ⟨fun h => h.1.elim (fun h' => False.elim (h.2 (hpi _ h'))) id,
      fun h => ⟨.inr h,(hs e h).2⟩⟩

theorem Initial.contribution (hw : I.Initial W)
    (hp : I.PrefixRun (fun _ => W.card) P) :
    (I.states.filter (fun X => inside W X = P)).card =
      ((I.defer W).trim (I.eligible W P)).states.card := by
  rw [trim_states]
  symm
  apply card_bij (fun Y _ => P ∪ Y)
  · intro Y hy
    obtain ⟨hr,he,_⟩ := join_suffix hw hp hy
    exact mem_filter.mpr ⟨mem_states.mpr hr,he⟩
  · intro Y hy Z hz heq
    have := congrArg (outside W) heq
    rwa [(join_suffix hw hp hy).2.2,(join_suffix hw hp hz).2.2] at this
  · intro X hx
    obtain ⟨hr,rfl⟩ := mem_filter.mp hx
    refine ⟨outside W X,hw.continuation (mem_states.mp hr),?_⟩
    ext e
    simp only [inside,outside,mem_filter,mem_union]
    tauto

theorem Initial.decomposition (hw : I.Initial W) :
    I.states.card = ∑ P ∈ I.prefixes (fun _ => W.card),
      ((I.defer W).trim (I.eligible W P)).states.card := by
  have h : Set.MapsTo (inside W) (↑I.states) (↑(I.prefixes (fun _ => W.card))) :=
    fun _ hx => I.mem_prefixes.mpr (hw.inside_prefix (mem_states.mp hx))
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun P hp => hw.contribution (I.mem_prefixes.mp hp)

end StableMatching.Market
