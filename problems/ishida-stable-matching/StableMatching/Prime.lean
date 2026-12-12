import StableMatching.Holding

/-!
Product factorization of reachable histories is exactly separation in
the shared-receiver graph. In particular we prove the converse that
Ishida tested experimentally. A counting argument gives the sharp floor
on the terminal number of proposals.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f : Event n} {X T : History n}
  {S : Finset (Agent n)}

/-- Predicate form of the Cartesian product condition on a cut of the
proposers. The two sides of the cut may use arbitrary reachable prefixes. -/
def ProductCut (S : Finset (Agent n)) : Prop :=
  ∀ X Y : History n, I.Reach X → I.Reach Y →
    I.Reach ((X.filter (fun e => e.1 ∈ S)) ∪ (Y.filter (fun e => e.1 ∉ S)))

def Prime : Prop :=
  ∀ S : Finset (Agent n), S.Nonempty → S ≠ univ → ¬ I.ProductCut S

/-- No receiver on this run has proposals from both sides of S. -/
def Separate (T : History n) (S : Finset (Agent n)) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, e.2 = f.2 → e.1 ∈ S → f.1 ∈ S

def Connected (T : History n) : Prop :=
  ∀ S : Finset (Agent n), S.Nonempty → S ≠ univ → ¬ Separate T S

variable {I}

private theorem restriction (h : I.Reach X) (sub : X ⊆ T)
    (P : Agent n → Prop) [DecidablePred P] (sep : ∀ a ∈ T, ∀ b ∈ T, a.2 = b.2 → P a.1 → P b.1) :
    I.Reach (X.filter (fun e => P e.1)) := by
  induction h with
  | start => rw [filter_empty]; exact .start
  | @step X e hx fresh can ih =>
    have sub' := (subset_insert e X).trans sub
    rw [filter_insert]
    by_cases he : P e.1
    · rw [if_pos he]
      refine .step (ih sub') (by simp [fresh]) ?_
      intro f hf
      obtain ⟨hfx, g, hg, hgf⟩ := can f hf
      have hp : P f.1 := hf.1.symm ▸ he
      exact ⟨mem_filter.mpr ⟨hfx, hp⟩, g,
        mem_filter.mpr ⟨hg, sep f (sub' hfx) g (sub' hg) hgf.1.symm hp⟩, hgf⟩
    · rw [if_neg he]
      exact ih sub'

private theorem projected_winner (h : I.Terminal T) (P : Agent n → Prop) [DecidablePred P]
    (hp : I.Reach (T.filter (fun e => P e.1))) (he : e ∈ T) (hpe : P e.1) :
    ∃ f ∈ I.held T, f.2 = e.2 ∧ P f.1 := by
  obtain ⟨f, hf, heq⟩ := I.best_at
    (show e ∈ T.filter (fun e => P e.1) from mem_filter.mpr ⟨he, hpe⟩)
  obtain ⟨hft, hpf⟩ := mem_filter.mp (held_subset hf)
  refine ⟨f, ?_, heq, hpf⟩
  by_contra hn
  obtain ⟨g, hg, hfg⟩ := h.later hft hn
  have hpg : P g.1 := hfg.1 ▸ hpf
  have := hp.previous (mem_filter.mpr ⟨hg, hpg⟩) f hfg
  exact (mem_held.mp hf).2 this.2

theorem Terminal.product_iff (h : I.Terminal T) (S : Finset (Agent n)) :
    I.ProductCut S ↔ Separate T S := by
  constructor
  · intro split e he f hf hcol heS
    by_contra hfS
    have left := split T ∅ h.reach .start
    have right := split ∅ T .start h.reach
    simp only [filter_empty, union_empty, empty_union] at left right
    obtain ⟨a, ha, hae, has⟩ := projected_winner h (fun p => p ∈ S) left he heS
    obtain ⟨b, hb, hbf, hbs⟩ := projected_winner h (fun p => p ∉ S) right hf hfS
    have hab := held_col ha hb (hae.trans (hcol.trans hbf.symm))
    exact hbs (hab ▸ has)
  · intro sep X Y hx hy
    apply (restriction hx (h.contains hx) (fun p => p ∈ S) sep).union
    apply restriction hy (h.contains hy) (fun p => p ∉ S)
    exact fun a ha b hb he hna hbs => hna (sep b hb a ha he.symm hbs)

theorem Terminal.prime_iff (h : I.Terminal T) : I.Prime ↔ Connected T := by
  simp only [Prime, Connected, h.product_iff]

/-- Count a lost offer once its sender and the final winning sender at
its receiver both belong to S. -/
private def internal (I : Market n) (T : History n) (S : Finset (Agent n)) : History n :=
  (T \ I.held T).filter (fun e => e.1 ∈ S ∧ ∃ f ∈ I.held T, f.2 = e.2 ∧ f.1 ∈ S)

private theorem add_crossing (he : e ∈ T) (hf : f ∈ I.held T) (heq : f.2 = e.2)
    (p : Agent n) (hp : p ∉ S) (h1 : e.1 ∈ insert p S) (h2 : f.1 ∈ insert p S)
    (h3 : p = e.1 ∨ p = f.1) (hne : e ≠ f) :
    (internal I T S).card < (internal I T (insert p S)).card := by
  have hnot : e ∉ I.held T := fun h => hne (held_col h hf heq.symm)
  have heout : e ∉ internal I T S := by
    intro hi
    obtain ⟨_, hes, g, hg, hge, hgs⟩ := mem_filter.mp hi
    have hgf := held_col hg hf (hge.trans heq.symm)
    rcases h3 with rfl | rfl
    · exact hp hes
    · exact hp (hgf ▸ hgs)
  have hsub : insert e (internal I T S) ⊆ internal I T (insert p S) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hnot⟩, h1, f, hf, heq, h2⟩
    obtain ⟨h', has, g, hg, hga, hgs⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h', mem_insert_of_mem has, g, hg, hga, mem_insert_of_mem hgs⟩
  have := card_le_card hsub
  rw [card_insert_of_not_mem heout] at this
  exact this

private theorem expand (h : Connected T) (hs : S.Nonempty) (hnu : S ≠ univ) (I : Market n) :
    ∃ p ∉ S, (internal I T S).card < (internal I T (insert p S)).card := by
  by_contra hn
  have close : ∀ e ∈ T, ∀ f ∈ I.held T, f.2 = e.2 → (e.1 ∈ S ↔ f.1 ∈ S) := by
    intro e he f hf hfe
    constructor
    · intro heS
      by_contra hfS
      have hne : e ≠ f := by intro h; exact hfS (h ▸ heS)
      exact hn ⟨f.1, hfS, add_crossing he hf hfe f.1 hfS
        (mem_insert_of_mem heS) (mem_insert_self _ _) (.inr rfl) hne⟩
    · intro hfS
      by_contra heS
      have hne : e ≠ f := by intro h; exact heS (h.symm ▸ hfS)
      exact hn ⟨e.1, heS, add_crossing he hf hfe e.1 heS
        (mem_insert_self _ _) (mem_insert_of_mem hfS) (.inl rfl) hne⟩
  apply h S hs hnu
  intro e he f hf heq hes
  obtain ⟨g, hg, hge⟩ := I.best_at he
  exact (close f hf g hg (hge.trans heq)).mpr ((close e he g hg hge).mp hes)

theorem Terminal.floor (h : I.Terminal T) (hp : I.Prime) (hn : 0 < n) :
    2*n-1 ≤ T.card := by
  let C := (univ : Finset (Agent n)).powerset.filter fun S =>
    S.Nonempty ∧ S.card ≤ (internal I T S).card+1
  let p : Agent n := ⟨0, hn⟩
  have h0 : {p} ∈ C := by simp [C]
  obtain ⟨S, hs, hmax⟩ := exists_max_image C card ⟨_, h0⟩
  obtain ⟨hsn, hsc⟩ := (mem_filter.mp hs).2
  have heq : S = univ := by
    by_contra hnu
    obtain ⟨a, ha, hlt⟩ := expand (h.prime_iff.mp hp) hsn hnu I
    have hc : insert a S ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), insert_nonempty _ _,
      by rw [card_insert_of_not_mem ha]; omega⟩
    have := hmax _ hc
    rw [card_insert_of_not_mem ha] at this
    omega
  have hsub : internal I T S ⊆ T \ I.held T := filter_subset _ _
  have hcard := card_le_card hsub
  rw [card_sdiff held_subset, h.held_card] at hcard
  have hbound := card_le_card h.first_subset
  rw [first_card] at hbound
  have hsize : S.card = n := by simp [heq]
  omega

end StableMatching.Market
