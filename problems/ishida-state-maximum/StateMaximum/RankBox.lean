import StateMaximum.RankUpdate

/-!
Turning the final designated matching into a certificate in the
original market. The free caps may use a lower estimate of the
ordinary loads, for example their values earlier in the run.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n b m : ℕ} (I : Market n) {e f : Event n} {p q r : Agent n} {X Y : History n}
  {W H : Finset (Agent n)} {c : Agent n → ℕ}

structure Filled (b : ℕ) (H W : Finset (Agent n)) (X : History n) : Prop where
  reach : (I.race b).Reach X
  rows : X.image Prod.fst ⊆ H
  touched : X.image Prod.snd = W
  designated : ∀ f ∈ X, b < I.position f
  size : H.card = W.card

variable {I}

theorem Filled.holders (hx : I.Filled b H W X) :
    (I.race b).holders X = H := by
  apply eq_of_subset_of_card_le ((image_subset_image held_subset).trans hx.rows)
  change H.card ≤ ((I.race b).holders X).card
  rw [hx.reach.holders_card,hx.touched,hx.size]

private theorem Filled.assign (hx : I.Filled b H W X) :
    ∃ μ : Agent n → Agent n,
      (∀ p ∈ H, (p,μ p) ∈ (I.race b).held X) ∧ H.image μ = W := by
  have ha : ∀ p : Agent n, ∃ r : Agent n, p ∈ H → (p,r) ∈ (I.race b).held X := by
    intro p
    by_cases hp : p ∈ H
    · rw [← hx.holders] at hp
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
      exact ⟨f.2,fun _ => hf⟩
    · exact ⟨p,fun h => False.elim (hp h)⟩
  choose μ hm using ha
  have inj : Set.InjOn μ (↑H : Set (Agent n)) := by
    intro p hp q hq he
    exact congrArg Prod.fst (held_col (hm p hp) (hm q hq) he)
  refine ⟨μ,hm,eq_of_subset_of_card_le ?_ ?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    rw [← hx.touched]
    exact mem_image_of_mem _ (held_subset (hm p hp))
  · rw [card_image_of_injOn inj,hx.size]

/-- Every designated offer in an outside row up to its cap must lose
strictly by rank. Undesignated offers are allowed without a rank test. -/
theorem Filled.protects (hx : I.Filled b H W X) (hw : I.Initial W)
    (hc : ∀ p ∉ H, c p ≤ W.card)
    (safe : ∀ p ∉ H, ∀ r, I.position (p,r) ≤ c p → b < I.position (p,r) →
      I.grade b (p,r) < I.load b X r) :
    ∃ μ, (I.ranked b).Protects H μ c := by
  obtain ⟨μ,hm,heq⟩ := hx.assign
  have hr : ∀ p ∈ H, μ p ∈ W := fun p hp => heq ▸ mem_image_of_mem μ hp
  refine ⟨μ,?_⟩
  intro p r hp
  change (if p ∈ H then I.ask (p,r) ≤ I.ask (p,μ p) else I.position (p,r) ≤ c p) at hp
  have hs : r ∈ W := by
    apply hw.position (e := (p,r)) |>.mp
    split at hp
    · rename_i h
      exact ((I.position_order (f := (p,r)) (e := (p,μ p)) rfl).mpr hp).trans
        (hw.position.mpr (hr p h))
    · rename_i h
      exact hp.trans (hc p h)
  refine ⟨mem_image.mp (show r ∈ H.image μ by rwa [heq]),?_⟩
  intro q hq hqr
  subst r
  have hq' := hm q hq
  have hd := hx.designated _ (held_subset hq')
  by_cases hu : b < I.position (p,μ q)
  · split at hp
    · rename_i h
      have ht := hm p h
      have hv := hx.designated _ (held_subset ht)
      have hle := (I.position_order (f := (p,μ q)) (e := (p,μ p)) rfl).mpr hp
      have he : (p,μ q) ∈ X := by
        apply hx.reach.mem_iff_position.mpr
        change (I.race b).position (p,μ q) ≤ pointers X (p,μ p).1
        rw [hx.reach.held_position ht,I.race_position hu,I.race_position hv]
        exact Nat.sub_le_sub_right hle b
      exact le_of_not_gt fun hlt => (mem_held.mp hq').2 ⟨_,he,rfl,hlt⟩
    · rename_i h
      have ht := safe p h _ hp hu
      rw [I.load_held hq'] at ht
      exact (I.ranked_strict ht).le
  · apply le_of_lt
    apply I.ranked_strict
    unfold grade
    omega

variable (I)

/-- The weighted indicator sum in (30), with i=k-1. -/
def loss (b m : ℕ) (Y : History n) (p : Agent n) :=
  ∑ i ∈ range m, if I.load b Y (I.target (b+i) p) ≤ i+1 then m-i else 0

/-- A conservative integer cap. Its loss is no larger than the right
side of (30). -/
def allowance (b m : ℕ) (Y : History n) (p : Agent n) :=
  b + (m - I.loss b m Y p)

variable {I}

theorem Filled.allowance_safe (hx : I.Filled b H W X) (hw : I.Initial W)
    (hy : Y ⊆ X) (hm : b + m ≤ W.card) :
    ∃ μ, (I.ranked b).Protects H μ (I.allowance b m Y) := by
  apply hx.protects hw
  · intro p _
    unfold allowance
    omega
  intro p _ r hc hd
  let i := I.position (p,r) - b - 1
  have he : I.position (p,r) = b + i + 1 := by unfold i; omega
  have ht : I.target (b+i) p = r := I.target_of_position he
  unfold allowance at hc
  by_contra hn
  have hh : I.load b Y (I.target (b+i) p) ≤ i+1 := by
    rw [ht]
    have hl := I.load_mono b hy r
    unfold grade at hn
    omega
  have hs : m-i ≤ I.loss b m Y p := by
    unfold loss
    have hu : i ∈ range m := mem_range.mpr (by omega)
    have h := single_le_sum (f := fun j =>
      if I.load b Y (I.target (b+j) p) ≤ j+1 then m-j else 0)
      (fun _ _ => Nat.zero_le _) hu
    simpa only [if_pos hh] using h
  omega

end StableMatching.Market
