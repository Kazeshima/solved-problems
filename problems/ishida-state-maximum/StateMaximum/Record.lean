import StateMaximum.Balance
import StateMaximum.Converse

/-!
Extremal trial counts can be recovered from a larger restriction.
A record on S has holders H and the remaining senders of S have
addressed every occupied receiver. The record is contained in the
restricted terminal run on S.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {H S E : Finset (Agent n)}
  {X Y : History n} {p : Agent n} {e : Event n}

structure Record (S H : Finset (Agent n)) (Y : History n) : Prop where
  reach : I.Reach Y
  sub : Y ⊆ I.run S
  held : I.holders Y = H
  full : ∀ p ∈ S, p ∉ H → pointers Y p = H.card

theorem single_offer (hs : S.Nonempty) :
    ∃ e ∈ I.held (I.run S), ∀ f ∈ I.run S, f.2 = e.2 → f = e := by
  have hx := (I.run_stopped S).reach
  have hsup := I.run_support S
  have hcard := I.addressed_card S
  generalize heq : I.run S = X at hx hsup hcard ⊢
  cases hx with
  | start => simp at hsup; exact False.elim (hs.ne_empty hsup.symm)
  | @step Y a hy hn hr =>
    have sub : I.holders Y ⊆ S := by
      rw [← hsup]
      exact image_subset_image (held_subset.trans (subset_insert _ _))
    have hnew : a.2 ∉ Y.image Prod.snd := by
      intro hm
      rw [image_insert,insert_eq_of_mem hm] at hcard
      have hh : I.holders Y = S := eq_of_subset_of_card_le sub
        (by rw [hy.holders_card,hcard])
      have ha : a.1 ∈ I.holders Y := by
        rw [hh,← hsup]
        exact mem_image_of_mem _ (mem_insert_self _ _)
      obtain ⟨f,hf,hfa⟩ := mem_image.mp ha
      exact ((hy.ready_iff hn).mp hr).2 f hf hfa
    have hu : ∀ f ∈ insert a Y, f.2 = a.2 → f = a := by
      intro f hf hfa
      rcases mem_insert.mp hf with h | h
      · exact h
      · exact False.elim (hnew (mem_image.mpr ⟨f,h,hfa⟩))
    refine ⟨a,mem_held.mpr ⟨mem_insert_self _ _,?_⟩,hu⟩
    rintro ⟨g,hg,hga⟩
    have he := hu g hg hga.1
    exact (ne_of_lt hga.2) (congrArg I.keep he.symm)

theorem record_exists (he : E ⊆ I.exceptional H) :
    ∃ Y, I.Record (H ∪ E) H Y := by
  let c : Agent n → ℕ := fun p => if p ∈ E then H.card else 0
  have hc : ∀ p, p ∉ H → c p < I.trials (insert p H) p := by
    intro p _
    by_cases hp : p ∈ E
    · simp [c,hp,(mem_filter.mp (he hp)).2]
    · simpa [c,hp] using I.trials_pos (mem_insert_self p H)
  obtain ⟨Y,hy,hh,hc'⟩ := I.grid_exists hc
  refine ⟨Y,hy,?_,hh,?_⟩
  · apply (I.run_stopped _).contains hy
    intro p hp
    have hn := not_or.mp (mt mem_union.mpr hp)
    simp [hc' _ hn.1,c,hn.2]
  · intro p hp hn
    simp [hc' _ hn,c,(mem_union.mp hp).resolve_left hn]

variable {I}

theorem Record.row_eq (hy : I.Record S H Y) (hp : p ∈ S) (hn : p ∉ H) :
    (Y.filter (fun f => f.1 = p)).image Prod.snd = Y.image Prod.snd := by
  apply eq_of_subset_of_card_le (image_subset_image (filter_subset _ _))
  have inj : Set.InjOn Prod.snd (↑(Y.filter (fun f => f.1 = p)) : Set (Event n)) :=
    fun _ ha _ hb hab => Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  rw [card_image_of_injOn inj,← hy.reach.holders_card,hy.held]
  exact (hy.full p hp hn).ge

theorem Record.all (hy : I.Record S H Y) (hp : p ∈ S) (hn : p ∉ H)
    {r : Agent n} (hr : r ∈ Y.image Prod.snd) : (p,r) ∈ Y := by
  rw [← hy.row_eq hp hn] at hr
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
  obtain ⟨hm,hfp⟩ := mem_filter.mp hf
  subst p
  exact hm

def owners (I : Market n) (S : Finset (Agent n)) (W : Finset (Agent n)) :=
  ((I.held (I.run S)).filter (fun f => f.2 ∈ W)).image Prod.fst

theorem Record.owners_eq (hy : I.Record S H Y) :
    I.owners S (Y.image Prod.snd) = H := by
  let F := (I.held (I.run S)).filter (fun f => f.2 ∈ Y.image Prod.snd)
  apply eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨hh,hr⟩ := mem_filter.mp hf
    have hs : f.1 ∈ S := by rw [← I.run_holders S]; exact mem_image_of_mem _ hh
    by_contra hn
    have hm : f ∈ Y := hy.all hs hn hr
    apply hn
    rw [← hy.held]
    refine mem_image.mpr ⟨f,mem_held.mpr ⟨hm,?_⟩,rfl⟩
    rintro ⟨g,hg,hgf⟩
    exact (mem_held.mp hh).2 ⟨g,hy.sub hg,hgf⟩
  · have hs : Y.image Prod.snd ⊆ F.image Prod.snd := by
      intro r hr
      obtain ⟨e,he,rfl⟩ := mem_image.mp hr
      obtain ⟨g,hg,hgr⟩ := I.best_at (hy.sub he)
      exact mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hgr.symm ▸ mem_image_of_mem _ he⟩,hgr⟩
    have inj : Set.InjOn Prod.fst (↑F : Set (Event n)) :=
      fun _ ha _ hb h => (I.run_stopped S).reach.held_row
        (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
    change H.card ≤ (F.image Prod.fst).card
    rw [card_image_of_injOn inj,← hy.held,hy.reach.holders_card]
    exact le_trans (card_le_card hs) card_image_le

theorem Record.last_free (hy : I.Record S H Y) (hne : (S \ H).Nonempty)
    (he : e ∈ I.held (I.run S))
    (hu : ∀ f ∈ I.run S, f.2 = e.2 → f = e) : e.1 ∉ H := by
  intro hp
  rw [← hy.owners_eq] at hp
  obtain ⟨f,hf,hfe⟩ := mem_image.mp hp
  obtain ⟨hh,hr⟩ := mem_filter.mp hf
  have heq := (I.run_stopped S).reach.held_row hh he hfe
  rw [heq] at hr
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have hall := hy.all hp hn hr
  have hpe := hu _ (hy.sub hall) rfl
  have hm : p ∈ I.owners S (Y.image Prod.snd) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hr⟩,congrArg Prod.fst hpe.symm⟩
  exact hn (hy.owners_eq ▸ hm)

end StableMatching.Market
