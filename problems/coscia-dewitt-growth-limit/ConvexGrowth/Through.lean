import ConvexGrowth.LineChoice
import Mathlib.Tactic.Push

/-! Initial free interval and the terminal point of each through path. -/
namespace ConvexGrowth
open Finset

variable {F : Finset ℕ} {B h D K Q C e : ℕ}

theorem fresh_interval (hf : F.card ≤ B) (a W : ℕ) :
    ∃ i ≤ B, ∀ x ∈ F, x < a+i*W ∨ a+(i+1)*W ≤ x := by
  classical
  by_contra! h
  have hh : ∀ i, ∃ x, i ≤ B → x ∈ F ∧ a+i*W ≤ x ∧ x < a+(i+1)*W := by
    intro i
    by_cases hi : i ≤ B
    · obtain ⟨x,hx,ht,hu⟩ := h i hi
      exact ⟨x,fun _ => ⟨hx,ht,hu⟩⟩
    exact ⟨0,by omega⟩
  let f (i : ℕ) := Classical.choose (hh i)
  have he (i : ℕ) (hi : i ≤ B) : f i ∈ F ∧ a+i*W ≤ f i ∧ f i < a+(i+1)*W :=
    Classical.choose_spec (hh i) hi
  have hcard : (range (B+1)).card ≤ F.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      exact (he i (by have := mem_range.mp hi; omega)).1
    intro i hi j hj h₀
    have h₁ := he i (by have := mem_range.mp hi; omega)
    have h₂ := he j (by have := mem_range.mp hj; omega)
    rcases lt_trichotomy i j with ht|ht|ht
    · have := Nat.mul_le_mul_right W (show i+1 ≤ j by omega)
      omega
    · exact ht
    · have := Nat.mul_le_mul_right W (show j+1 ≤ i by omega)
      omega
  rw [card_range] at hcard
  omega

theorem terminal_index (hD : 0 < D) (he : e ≤ 1) (hC : C+16 ≤ D)
    (hq : Q + (D+4)*D ≤ h) :
    ∃ j, D+2 ≤ j ∧ Q+C+(j+e)*D < h ∧ h ≤ Q+C+(j+e)*D+D := by
  have hh : Q+C+(D+3)*D < h := by
    rw [Nat.add_mul] at hq ⊢
    omega
  let n := (h-1-(Q+C))/D
  have hl : D+3 ≤ n := (Nat.le_div_iff_mul_le hD).mpr (by omega)
  have hu := Nat.div_add_mod (h-1-(Q+C)) D
  have hm := Nat.mod_lt (h-1-(Q+C)) hD
  change D*n + _ = _ at hu
  rw [Nat.mul_comm D n] at hu
  refine ⟨n-e,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : e ≤ n)]
  omega

theorem through_end (hf : F.card ≤ B) (hD : 4*(B+2*K)+32 ≤ D)
    (hq : Q+(D+4)*D ≤ h) (he : e ≤ 1) (A : ℕ) :
    ∃ C j, 8 ≤ C ∧ C+16 ≤ D ∧ (Q+C)%4 = (A+2)%4 ∧
      (∀ j, Q+C+j*D ∉ F) ∧ D+2 ≤ j ∧
      h+K ≤ Q+C+(j+e)*D+D ∧ Q+C+(j+e)*D+K < h := by
  obtain ⟨C,hl,hu,ha,hf,hz⟩ := choose_through hf hD Q A h
  obtain ⟨j,hj,h₁,h₂⟩ := terminal_index (by omega) he hu hq
  exact ⟨C,j,hl,hu,ha,hf,hj,hz _ (Nat.add_mul_mod_self_right _ _ _) (by omega) h₁⟩

end ConvexGrowth
