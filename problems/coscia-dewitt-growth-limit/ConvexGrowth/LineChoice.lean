import ConvexGrowth.Spread
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Choosing a linear residue for one of the through connections. -/
namespace ConvexGrowth
open Finset

variable {B K D A Q h C : ℕ} {F : Finset ℕ}

theorem fresh_residue (R : Finset ℕ) (Q A : ℕ) (hD : 4*R.card+32 ≤ D) :
    ∃ C, 8 ≤ C ∧ C+16 ≤ D ∧ (Q+C)%4 = (A+2)%4 ∧ (Q+C)%D ∉ R := by
  let c (i : ℕ) := 8+4*i+(A+6-Q%4)%4
  have hc : ∀ i ≤ R.card, 8 ≤ c i ∧ c i+16 ≤ D ∧ (Q+c i)%4 = (A+2)%4 := by
    intro i hi
    unfold c
    omega
  by_contra hn
  have hh : (range (R.card+1)).card ≤ R.card := by
    refine card_le_card_of_injOn (fun i => (Q+c i)%D) ?_ ?_
    · intro i hi
      obtain ⟨hl,hu,he⟩ := hc i (by have := mem_range.mp hi; omega)
      by_contra ho
      exact hn ⟨_,hl,hu,he,ho⟩
    · intro i hi j hj he
      have h₁ := hc i (by have := mem_range.mp hi; omega)
      have h₂ := hc j (by have := mem_range.mp hj; omega)
      rcases lt_trichotomy (Q+c i) (Q+c j) with hh|hh|hh
      · have := mod_separated hh he
        omega
      · unfold c at hh
        omega
      · have := mod_separated hh he.symm
        omega
  rw [card_range] at hh
  omega

def avoid (F : Finset ℕ) (h D K : ℕ) :=
  (F ∪ Ico (h-D) (h-D+K) ∪ Ico (h-K) h).image (fun x => x%D)

theorem avoid_size (hf : F.card ≤ B) :
    (avoid F h D K).card ≤ B+2*K := by
  unfold avoid
  apply card_image_le.trans
  apply (card_union_le _ _).trans
  have := card_union_le F (Ico (h-D) (h-D+K))
  rw [Nat.card_Ico] at this ⊢
  omega

theorem choose_through (hf : F.card ≤ B) (hD : 4*(B+2*K)+32 ≤ D)
    (Q A h : ℕ) :
    ∃ C, 8 ≤ C ∧ C+16 ≤ D ∧ (Q+C)%4 = (A+2)%4 ∧
      (∀ j, Q+C+j*D ∉ F) ∧
      (∀ z, z%D = (Q+C)%D → h-D ≤ z → z < h → h+K ≤ z+D ∧ z+K < h) := by
  obtain ⟨C,hl,hu,he,hc⟩ := fresh_residue (D:=D) (avoid F h D K) Q A
    (by have hh := avoid_size (h:=h) (D:=D) (K:=K) hf; omega)
  refine ⟨C,hl,hu,he,?_,?_⟩
  · intro j hj
    exact hc (mem_image.mpr ⟨_,mem_union.mpr (.inl (mem_union.mpr (.inl hj))),
      Nat.add_mul_mod_self_right _ _ _⟩)
  · intro z hz h₁ h₂
    have hz' : z ∉ Ico (h-D) (h-D+K) := by
      intro hx
      exact hc (mem_image.mpr ⟨_,mem_union.mpr (.inl (mem_union.mpr (.inr hx))),hz⟩)
    have hz'' : z ∉ Ico (h-K) h := by
      intro hx
      exact hc (mem_image.mpr ⟨_,mem_union.mpr (.inr hx),hz⟩)
    rw [mem_Ico] at hz' hz''
    omega

end ConvexGrowth
