import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! The intervals charged in the dense case overlap at most O(M)
times. Translate labels to positive integers and include a sentinel
marker at zero, making the initial gap an ordinary gap. -/
namespace ConvexGrowth
open Finset

def WindowCount (H : Finset ℕ) (S A : ℕ) :=
  ∀ x y, y ≤ x+2*S → (H.filter (fun h => x ≤ h ∧ h ≤ y)).card ≤ A

def GapCount (H T : Finset ℕ) (A : ℕ) :=
  ∀ p y, p ∈ T → (∀ t ∈ T, t ≤ y → t ≤ p) →
    (H.filter (fun h => p < h ∧ h ≤ y)).card ≤ A

def FirstMarker (H T : Finset ℕ) (S : ℕ) (stop : ℕ → ℕ) :=
  ∀ h ∈ H, ∀ t ∈ T, h+2*S ≤ t → stop h ≤ t

variable {H T : Finset ℕ} {S A : ℕ} {stop : ℕ → ℕ}

theorem three_windows (ht : 0 ∈ T) (hw : WindowCount H S A)
    (hg : GapCount H T A) (hf : FirstMarker H T S stop) (y : ℕ) :
    (H.filter (fun h => h ≤ y ∧ y < stop h+S)).card ≤ 3*A := by
  let lower := T.filter (fun p => p ≤ y-S)
  have hn : lower.Nonempty := ⟨0,mem_filter.mpr ⟨ht,Nat.zero_le _⟩⟩
  let p := lower.max' hn
  have hp : p ∈ T ∧ p ≤ y-S := mem_filter.mp (lower.max'_mem hn)
  have hl : ∀ t ∈ T, t ≤ y-S → t ≤ p := by
    intro t h he
    exact lower.le_max' t (mem_filter.mpr ⟨h,he⟩)
  let U := H.filter (fun h => p-2*S ≤ h ∧ h ≤ p)
  let V := H.filter (fun h => p < h ∧ h ≤ y-S)
  let W := H.filter (fun h => y-S ≤ h ∧ h ≤ y)
  have hU : U.card ≤ A := hw _ _ (by omega)
  have hV : V.card ≤ A := hg p (y-S) hp.1 hl
  have hW : W.card ≤ A := hw _ _ (by omega)
  have hh : H.filter (fun h => h ≤ y ∧ y < stop h+S) ⊆ U ∪ V ∪ W := by
    intro h h'
    obtain ⟨hH,hy,hu⟩ := mem_filter.mp h'
    have h₀ : p-2*S ≤ h := by
      by_contra hlt
      have := hf h hH p hp.1 (by omega)
      omega
    by_cases h₁ : h ≤ p
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hH,h₀,h₁⟩))))
    by_cases h₂ : h ≤ y-S
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hH,by omega,h₂⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hH,by omega,hy⟩))
  have := card_union_le U V
  have := card_union_le (U ∪ V) W
  have := card_le_card hh
  omega

end ConvexGrowth
