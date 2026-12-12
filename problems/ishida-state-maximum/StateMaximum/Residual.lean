import StateMaximum.Weighted

/-!
For a positive common prefix, the possible suffix proposer sets are
exactly the subsets of one canonical set. This reduces equality in the
weighted bound to simultaneous extremality on every such subset.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (W : Finset (Agent n))
  {X Y : History n} {E : Finset (Agent n)}

def completePrefix := I.cappedRun (fun _ => W.card) univ
def remainder := I.eligible W (I.completePrefix W)

theorem complete_prefix_run : I.PrefixRun (fun _ => W.card) (I.completePrefix W) :=
  ⟨(I.capped_stop _ _).reach,I.capped_le _ _⟩

theorem complete_inactive :
    I.inactive (fun _ => W.card) (I.completePrefix W) = univ := by
  apply eq_univ_of_forall
  intro p
  apply I.mem_inactive.mpr
  by_cases hp : p ∈ I.holders (I.completePrefix W)
  · exact .inl hp
  · have h := (I.capped_stop (fun _ => W.card) univ).filled hp
    exact .inr (by simpa using h)

variable {I W}

theorem Initial.remainder_card (hw : I.Initial W) : (I.remainder W).card = n - W.card := by
  rw [remainder,hw.eligible_card (I.complete_prefix_run W),I.complete_inactive]
  simp

theorem PrefixRun.eligible_subset (hx : I.PrefixRun (fun _ => W.card) X) :
    I.eligible W X ⊆ I.remainder W := by
  have sub : X ⊆ I.completePrefix W := by
    apply (I.capped_stop _ _).contains hx.1
    intro p _
    simpa using hx.2 p
  have hy := I.complete_prefix_run W
  intro p hp
  obtain ⟨he,hf⟩ := mem_eligible.mp hp
  have h : pointers (I.completePrefix W) p = W.card :=
    le_antisymm (hy.2 _) (le_trans he.ge (pointers_mono sub p))
  apply mem_eligible.mpr
  refine ⟨h,?_⟩
  intro hn
  obtain ⟨e,hm,rfl⟩ := mem_image.mp hn
  have hxe : e ∈ X := by
    rw [hx.1.mem_iff_position,he,← h]
    exact hy.1.position_le (held_subset hm)
  apply hf
  refine mem_image.mpr ⟨e,mem_held.mpr ⟨hxe,?_⟩,rfl⟩
  rintro ⟨g,hg,hge⟩
  exact (mem_held.mp hm).2 ⟨g,sub hg,hge⟩

theorem eligible_exists (hd : 0 < W.card) (he : E ⊆ I.remainder W) :
    ∃ X, I.PrefixRun (fun _ => W.card) X ∧ I.eligible W X = E := by
  let c : Agent n → ℕ := fun p => if p ∈ E then W.card else 0
  have hc : ∀ p, p ∉ I.holders (I.completePrefix W) →
      c p ≤ pointers (I.completePrefix W) p := by
    intro p _
    by_cases hp : p ∈ E
    · simp [c,hp,(mem_eligible.mp (he hp)).1]
    · simp [c,hp]
  have hy := I.complete_prefix_run W
  obtain ⟨X,hx,hs,hh,hc'⟩ := hy.1.lower rfl hc
  refine ⟨X,⟨hx,fun p => le_trans (pointers_mono hs p) (hy.2 p)⟩,?_⟩
  ext p
  rw [mem_eligible,hh]
  constructor
  · rintro ⟨hm,hf⟩
    by_contra hn
    rw [hc' p hf,show c p = 0 by simp [c,hn]] at hm
    omega
  · intro hp
    have hf := (mem_eligible.mp (he hp)).2
    exact ⟨by simp [hc' p hf,c,hp],hf⟩

theorem Initial.weighted_iff (hw : I.Initial W) (hd : 0 < W.card) {M : ℕ → ℕ}
    (bound : ∀ j ≤ n-W.card, ∀ T : Market j, T.states.card ≤ M j) :
    I.states.card = I.weighted W.card M ↔
      ∀ E ⊆ I.remainder W, ((I.defer W).limited E 0).card = M E.card := by
  let T := I.prefixes (fun _ => W.card)
  let f := fun P => ((I.defer W).limited (I.eligible W P) 0).card
  let g := fun P => M (I.eligible W P).card
  have h1 : I.states.card = ∑ P ∈ T, f P := by
    rw [hw.decomposition]
    exact sum_congr rfl fun P _ => (I.defer W).trim_states _
  have h2 : I.weighted W.card M = ∑ P ∈ T, g P := by
    rw [I.weighted_eq]
    exact sum_congr rfl fun P hp => congrArg M (hw.eligible_card (I.mem_prefixes.mp hp)).symm
  have hle : ∀ P ∈ T, f P ≤ g P := by
    intro P hp
    unfold f g
    rw [← trim_states]
    apply bound
    rw [← hw.remainder_card]
    exact card_le_card (I.mem_prefixes.mp hp).eligible_subset
  rw [h1,h2]
  constructor
  · intro h E he
    obtain ⟨P,hp,rfl⟩ := eligible_exists hd he
    have hm : P ∈ T := I.mem_prefixes.mpr hp
    apply le_antisymm (hle P hm)
    exact le_of_not_gt (fun hlt => (sum_lt_sum hle ⟨P,hm,hlt⟩).ne h)
  · intro h
    exact sum_congr rfl fun P hp => h _ (I.mem_prefixes.mp hp).eligible_subset

end StableMatching.Market
