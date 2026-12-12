import ConvexGrowth.Multiplicity

/-! Derive the window and gap hypotheses from the crossing charges at
the original markers. Unmarked cycles may use the sentinel at zero. -/
namespace ConvexGrowth
open Finset

def Marked (H T : Finset ℕ) (tag : ℕ → ℕ) (A : ℕ) :=
  (∀ h ∈ H, tag h ∈ T ∧ tag h ≤ h) ∧
  (∀ t ∈ T, (H.filter (fun h => tag h ≤ t ∧ t ≤ h)).card ≤ A)

def Separated (H : Finset ℕ) (tag side : ℕ → ℕ) (S D : ℕ) :=
  (∀ h ∈ H, 0 < tag h → side h < D) ∧
  ∀ h ∈ H, ∀ j ∈ H, h ≠ j → 0 < tag h → 0 < tag j → side h = side j →
    tag h + 2*S < tag j ∨ tag j + 2*S < tag h

variable {H T : Finset ℕ} {S A D : ℕ} {tag side : ℕ → ℕ}

theorem close_count (hs : Separated H tag side S D) {x y : ℕ} (hy : y ≤ x+2*S) :
    (H.filter (fun h => x < tag h ∧ tag h ≤ y)).card ≤ D := by
  apply le_trans _ (card_range D).le
  apply card_le_card_of_injOn side
  · intro h hh
    obtain ⟨hl,hu⟩ := mem_filter.mp hh
    exact mem_range.mpr (hs.1 h hl (by omega))
  · intro h hh j hj he
    obtain ⟨hl,hu⟩ := mem_filter.mp hh
    obtain ⟨jl,ju⟩ := mem_filter.mp hj
    by_contra hn
    have := hs.2 h hl j jl hn (by omega) (by omega) he
    omega

theorem marked_gaps (hm : Marked H T tag A) (D : ℕ) : GapCount H T (A+D) := by
  intro p y hp hf
  apply le_trans _ ((hm.2 p hp).trans (Nat.le_add_right A D))
  apply card_le_card
  intro h hh
  obtain ⟨hl,hp',hy⟩ := mem_filter.mp hh
  have ht := hm.1 h hl
  exact mem_filter.mpr ⟨hl,hf (tag h) ht.1 (ht.2.trans hy),hp'.le⟩

theorem marked_windows (ht : 0 ∈ T) (hm : Marked H T tag A)
    (hs : Separated H tag side S D) : WindowCount H S (A+D) := by
  intro x y he
  let lower := T.filter (fun t => t ≤ x)
  have hn : lower.Nonempty := ⟨0,mem_filter.mpr ⟨ht,Nat.zero_le _⟩⟩
  let p := lower.max' hn
  have hp : p ∈ T ∧ p ≤ x := mem_filter.mp (lower.max'_mem hn)
  have h₁ := hm.2 p hp.1
  have h₂ := close_count hs he
  apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))
  apply card_le_card
  intro h hh
  obtain ⟨hl,hx,hy⟩ := mem_filter.mp hh
  have hh' := hm.1 h hl
  by_cases hv : tag h ≤ x
  · have hl' : tag h ≤ p := lower.le_max' (tag h) (mem_filter.mpr ⟨hh'.1,hv⟩)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hl,hl',hp.2.trans hx⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨hl,by omega,hh'.2.trans hy⟩))

end ConvexGrowth
