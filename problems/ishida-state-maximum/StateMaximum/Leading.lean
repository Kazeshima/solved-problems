import StateMaximum.PrefixCount
import StateMaximum.Converse

/-!
Separate the offers to a common leading block W, in arbitrary row
orders. The eligible suffix proposers are precisely the proposers
who have exhausted W and are no longer held in the prefix.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (W : Finset (Agent n)) {X Y : History n}
  {e f : Event n} {p : Agent n}

def Initial : Prop :=
  ∀ ⦃f e⦄, f.1 = e.1 → f.2 ∈ W → e.2 ∉ W → I.Earlier f e

def inside (X : History n) := X.filter (fun e => e.2 ∈ W)
def outside (X : History n) := X.filter (fun e => e.2 ∉ W)

def eligible (X : History n) := I.inactive (fun _ => W.card) X \ I.holders X

/-- Move W behind all other receivers. -/
def defer : Market n where
  ask e := if e.2 ∈ W then I.ask e + (univ.sup I.ask + 1) else I.ask e
  keep := I.keep
  ask_inj := by
    intro e f hp he
    have hu : I.ask e ≤ univ.sup I.ask := le_sup (f := I.ask) (mem_univ e)
    have hv : I.ask f ≤ univ.sup I.ask := le_sup (f := I.ask) (mem_univ f)
    apply I.ask_inj hp
    split_ifs at he <;> omega
  keep_inj := I.keep_inj

theorem defer_initial : (I.defer W).Initial Wᶜ := by
  intro f e hp hf he
  have hu : I.ask f ≤ univ.sup I.ask := le_sup (f := I.ask) (mem_univ f)
  rw [mem_compl] at hf
  rw [mem_compl,not_not] at he
  refine ⟨hp,?_⟩
  simp only [defer,if_neg hf,if_pos he]
  omega

theorem defer_earlier (he : e.2 ∉ W) :
    (I.defer W).Earlier f e ↔ f.2 ∉ W ∧ I.Earlier f e := by
  have hu : I.ask e ≤ univ.sup I.ask := le_sup (f := I.ask) (mem_univ e)
  by_cases hf : f.2 ∈ W
  · have hn : ¬ I.ask f + (univ.sup I.ask + 1) < I.ask e := by omega
    simp [defer,Earlier,he,hf,hn]
  · simp [defer,Earlier,he,hf]

variable {I W}

theorem mem_eligible : p ∈ I.eligible W X ↔
    pointers X p = W.card ∧ p ∉ I.holders X := by
  rw [eligible,mem_sdiff,I.mem_inactive]
  tauto

theorem Initial.position (hw : I.Initial W) :
    I.position e ≤ W.card ↔ e.2 ∈ W := by
  let R := univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e)
  change R.card ≤ W.card ↔ _
  constructor
  · intro hm
    by_contra hn
    have h : insert e.2 W ⊆ R := by
      intro r hr
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · exact (hw (f := (e.1,r)) (e := e) rfl hr hn).2.le
    have := card_le_card h
    rw [card_insert_of_not_mem hn] at this
    omega
  · intro he
    apply card_le_card
    intro r hr
    exact by_contra (fun hn => (not_lt_of_ge (mem_filter.mp hr).2)
      (hw (f := e) (e := (e.1,r)) rfl he hn).2)

theorem Initial.prefix_iff (hw : I.Initial W) (hx : I.Reach X) :
    I.PrefixRun (fun _ => W.card) X ↔ X.image Prod.snd ⊆ W := by
  constructor
  · rintro ⟨_,hb⟩ r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact hw.position.mp (le_trans (hx.position_le he) (hb _))
  · intro hs
    refine ⟨hx,fun p => le_trans (hx.pointers_le p) ?_⟩
    rw [hx.holders_card]
    exact card_le_card hs

theorem Initial.inside_prefix (hw : I.Initial W) (hx : I.Reach X) :
    I.PrefixRun (fun _ => W.card) (inside W X) := by
  have hr : I.Reach (inside W X) := by
    induction hx with
    | start => simp only [inside,filter_empty]; exact .start
    | @step X e _ hn hr ih =>
      unfold inside at *
      rw [filter_insert]
      split
      · rename_i he
        apply Reach.step ih (fun h => hn (mem_filter.mp h).1)
        intro f hf
        have hfw : f.2 ∈ W := by
          by_contra hw'
          exact (not_lt_of_ge hf.2.le) (hw hf.1.symm he hw').2
        obtain ⟨hfx,g,hg,hgf⟩ := hr f hf
        exact ⟨mem_filter.mpr ⟨hfx,hfw⟩,g,mem_filter.mpr ⟨hg,hgf.1.symm ▸ hfw⟩,hgf⟩
      · exact ih
  apply (hw.prefix_iff hr).mpr
  intro r hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hr
  exact (mem_filter.mp he).2

theorem Initial.eligible_card (hw : I.Initial W)
    (hx : I.PrefixRun (fun _ => W.card) X) :
    (I.eligible W X).card = (I.inactive (fun _ => W.card) X).card - W.card := by
  have sub : I.holders X ⊆ I.inactive (fun _ => W.card) X :=
    fun _ hp => I.mem_inactive.mpr (.inl hp)
  have hc : (I.holders X).card ≤ W.card := by
    rw [hx.1.holders_card]
    exact card_le_card ((hw.prefix_iff hx.1).mp hx)
  by_cases h : (I.eligible W X).Nonempty
  · obtain ⟨p,hp⟩ := h
    have hge := hx.1.pointers_le p
    rw [(mem_eligible.mp hp).1] at hge
    rw [eligible,card_sdiff sub,le_antisymm hc hge]
  · have h' : I.inactive (fun _ => W.card) X ⊆ I.holders X :=
      fun p hp => by_contra (fun hn => h ⟨p,mem_sdiff.mpr ⟨hp,hn⟩⟩)
    rw [eligible,card_sdiff sub,Subset.antisymm h' sub]
    omega

theorem Initial.outside_eligible (hw : I.Initial W) (hx : I.Reach X) (he : e ∈ outside W X) :
    e.1 ∈ I.eligible W (inside W X) := by
  obtain ⟨he,hen⟩ := mem_filter.mp he
  have hready : ∀ f, f.1 = e.1 → f.2 ∈ W → f ∈ inside W X ∧ I.Rejected (inside W X) f := by
    intro f hf h
    obtain ⟨hfx,g,hg,hgf⟩ := hx.previous he f (hw hf h hen)
    exact ⟨mem_filter.mpr ⟨hfx,h⟩,g,mem_filter.mpr ⟨hg,hgf.1.symm ▸ h⟩,hgf⟩
  have hi := hw.inside_prefix hx
  apply mem_eligible.mpr
  constructor
  · have hle := hi.2 e.1
    let row := (inside W X).filter (fun a => a.1 = e.1)
    have hs : W ⊆ row.image Prod.snd := by
      intro r hr
      have hf := (hready (e.1,r) rfl hr).1
      exact mem_image.mpr ⟨(e.1,r),mem_filter.mpr ⟨hf,rfl⟩,rfl⟩
    exact le_antisymm hle (le_trans (card_le_card hs) card_image_le)
  · intro hp
    obtain ⟨f,hf,hfe⟩ := mem_image.mp hp
    exact (mem_held.mp hf).2 (hready _ hfe (mem_filter.mp (held_subset hf)).2).2

end StableMatching.Market
