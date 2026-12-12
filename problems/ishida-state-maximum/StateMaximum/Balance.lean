import StateMaximum.Exceptional
import Mathlib.Data.Fintype.EquivFin

/-!
The restricted market on the senders S and the receivers they address
at termination has the same state set up to relabelling. In particular
the extremal function for balanced markets bounds all such restrictions.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (S : Finset (Agent n))

theorem addressed_card : ((I.run S).image Prod.snd).card = S.card := by
  rw [← (I.run_stopped S).reach.holders_card,I.run_holders]

def embed (e : Event S.card) : Event n :=
  (((equivFin S).symm e.1).val,((equivFinOfCardEq (I.addressed_card S)).symm e.2).val)

theorem embed_fst {e f : Event S.card} :
    (I.embed S e).1 = (I.embed S f).1 ↔ e.1 = f.1 :=
  ⟨fun h => (equivFin S).symm.injective (Subtype.ext h),
    fun h => by simp [embed,h]⟩

theorem embed_snd {e f : Event S.card} :
    (I.embed S e).2 = (I.embed S f).2 ↔ e.2 = f.2 :=
  ⟨fun h => (equivFinOfCardEq (I.addressed_card S)).symm.injective (Subtype.ext h),
    fun h => by simp [embed,h]⟩

theorem embed_inj : Function.Injective (I.embed S) :=
  fun _ _ h => Prod.ext ((I.embed_fst S).mp (congrArg Prod.fst h))
    ((I.embed_snd S).mp (congrArg Prod.snd h))

theorem embed_covers {e} (he : e ∈ I.run S) : ∃ f, I.embed S f = e := by
  have hp : e.1 ∈ S := by rw [← I.run_support S]; exact mem_image_of_mem _ he
  refine ⟨(equivFin S ⟨e.1,hp⟩,equivFinOfCardEq (I.addressed_card S)
    ⟨e.2,mem_image_of_mem _ he⟩),?_⟩
  simp [embed]

def trim : Market S.card where
  ask e := I.ask (I.embed S e)
  keep e := I.keep (I.embed S e)
  ask_inj h he := I.embed_inj S (I.ask_inj ((I.embed_fst S).mpr h) he)
  keep_inj h he := I.embed_inj S (I.keep_inj ((I.embed_snd S).mpr h) he)

theorem trim_earlier {e f} :
    (I.trim S).Earlier e f ↔ I.Earlier (I.embed S e) (I.embed S f) := by
  simp only [Earlier,trim,I.embed_fst]

theorem trim_beats {e f} :
    (I.trim S).Beats e f ↔ I.Beats (I.embed S e) (I.embed S f) := by
  simp only [Beats,trim,I.embed_snd]

private theorem reaches_trim {X} (hx : I.Reach X) (hs : X ⊆ I.run S) :
    ∃ Y, (I.trim S).Reach Y ∧ Y.image (I.embed S) = X := by
  induction hx with
  | start => exact ⟨∅,.start,image_empty _⟩
  | @step X e _ hn hr ih =>
    obtain ⟨Y,hy,rfl⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨f,rfl⟩ := I.embed_covers S (hs (mem_insert_self _ _))
    refine ⟨insert f Y,.step hy (fun h => hn (mem_image_of_mem _ h)) ?_,image_insert _ _ _⟩
    intro a ha
    obtain ⟨had,g,hg,hg'⟩ := hr _ ((I.trim_earlier S).mp ha)
    obtain ⟨b,hb,hba⟩ := mem_image.mp had
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    exact ⟨I.embed_inj S hba ▸ hb,d,hd,(I.trim_beats S).mpr hg'⟩

private theorem embed_reach {Y} (hy : (I.trim S).Reach Y) :
    I.Reach (Y.image (I.embed S)) ∧ Y.image (I.embed S) ⊆ I.run S := by
  induction hy with
  | start => rw [image_empty]; exact ⟨.start,empty_subset _⟩
  | @step Y e _ hn hr ih =>
    have take : ∀ a, I.Earlier a (I.embed S e) → a ∈ I.run S →
        a ∈ Y.image (I.embed S) ∧ I.Rejected (Y.image (I.embed S)) a := by
      intro a ha hm
      obtain ⟨b,rfl⟩ := I.embed_covers S hm
      obtain ⟨hb,g,hg,hgb⟩ := hr _ ((I.trim_earlier S).mpr ha)
      exact ⟨mem_image_of_mem _ hb,I.embed S g,mem_image_of_mem _ hg,
        (I.trim_beats S).mp hgb⟩
    have he : I.embed S e ∈ I.run S := by
      have hp : (I.embed S e).1 ∈ I.holders (I.run S) := by
        rw [I.run_holders]
        exact ((equivFin S).symm e.1).property
      obtain ⟨a,ha,hae⟩ := mem_image.mp hp
      rcases lt_trichotomy (I.ask a) (I.ask (I.embed S e)) with h | h | h
      · obtain ⟨_,g,hg,hga⟩ := take a ⟨hae,h⟩ (held_subset ha)
        exact False.elim ((mem_held.mp ha).2 ⟨g,ih.2 hg,hga⟩)
      · exact I.ask_inj hae h ▸ held_subset ha
      · exact ((I.run_stopped S).reach.previous (held_subset ha) _ ⟨hae.symm,h⟩).1
    rw [image_insert]
    refine ⟨.step ih.1 ?_ (fun a ha => take a ha
      ((I.run_stopped S).reach.previous he _ ha).1),insert_subset he ih.2⟩
    intro h
    obtain ⟨f,hf,hfe⟩ := mem_image.mp h
    exact hn (I.embed_inj S hfe ▸ hf)

theorem limited_iff_run {X} :
    X ∈ I.limited S 0 ↔ I.Reach X ∧ X ⊆ I.run S := by
  rw [I.mem_limited]
  constructor
  · exact fun ⟨hr,hb,_⟩ => ⟨hr,(I.run_stopped S).contains hr hb⟩
  · exact fun ⟨hr,hs⟩ => ⟨hr,fun p hp => le_trans (pointers_mono hs p)
      ((I.run_stopped S).bound p hp),fun _ _ => Nat.zero_le _⟩

theorem trim_states : (I.trim S).states.card = (I.limited S 0).card := by
  apply card_bij (fun Y _ => Y.image (I.embed S))
  · exact fun _ hy => (I.limited_iff_run S).mpr (I.embed_reach S (mem_states.mp hy))
  · exact fun _ _ _ _ h => image_injective (I.embed_inj S) h
  · intro X hx
    obtain ⟨hr,hs⟩ := (I.limited_iff_run S).mp hx
    obtain ⟨Y,hy,hxy⟩ := I.reaches_trim S hr hs
    exact ⟨Y,mem_states.mpr hy,hxy⟩

end StableMatching.Market
