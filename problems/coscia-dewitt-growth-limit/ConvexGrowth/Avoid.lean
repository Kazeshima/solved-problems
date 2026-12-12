import ConvexGrowth.Residues
import ConvexGrowth.Spread
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! A common horizontal shift avoiding all forbidden positions.
We even avoid the forbidden positions on the infinite extensions
of the arms. -/
namespace ConvexGrowth

variable {F : Finset ℕ} {D R r A : ℕ}

theorem shift_available (hD : 0 < D) (hR : D < R*R)
    (hf : F.card*(r*(2*(R+1))) ≤ D/4) (A : ℕ) :
    ∃ s ≤ D/4, ∀ i < r, ∀ e ≤ 1, ∀ j, A+s+valley D 0 i e j ∉ F := by
  by_contra! h
  have bad : ∀ s : Fin (D/4+1), ∃ i : Fin r, ∃ e : Fin 2, ∃ j : ℕ,
      A+s.val+valley D 0 i.val e.val j ∈ F := by
    intro s
    obtain ⟨i,hi,e,he,j,hj⟩ := h s.val (by omega)
    exact ⟨⟨i,hi⟩,⟨e,by omega⟩,j,hj⟩
  choose i e j hit using bad
  have hr : 0 < R := by
    by_contra hn
    simp [show R=0 by omega] at hR
  let assign : Fin (D/4+1) → ↥F × Fin r × Fin 2 × Fin (R+1) := fun s =>
    (⟨_,hit s⟩,i s,e s,⟨color D R (j s),color_bound _ _ hr⟩)
  have hh : Function.Injective assign := by
    intro s t he
    simp only [assign,Prod.mk.injEq,Subtype.mk.injEq,Fin.mk.injEq] at he
    obtain ⟨hl,hi,hu,hc⟩ := he
    rw [hi,hu] at hl
    unfold valley at hl
    apply Fin.ext
    apply same_shift (C:=residue 0 (i t).val (e t).val) (e:=(e t).val)
      hD hR (by omega) (by omega) hc
    omega
  have := Fintype.card_le_of_injective assign hh
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at this
  omega

theorem stride_room {x : ℕ} (hx : 1 ≤ x) (hf : F.card ≤ x) (hr : r ≤ x) :
    F.card*(r*(2*(40*x^3+1+1))) ≤ (1600*x^6)/4 := by
  apply le_trans (Nat.mul_le_mul hf (Nat.mul_le_mul_right _ hr))
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have h₁ := Nat.pow_le_pow_right hx (by decide : 5 ≤ 6)
  have h₂ := Nat.pow_le_pow_right hx (by decide : 2 ≤ 6)
  nlinarith only [h₁,h₂,Nat.zero_le (x^6)]

theorem valley_shift {B K : ℕ} (hf : F.card ≤ B) (hr : r ≤ B) (A : ℕ) :
    let D := 1600*(B+K+1)^6
    ∃ s ≤ D/4, ∀ i < r, ∀ e ≤ 1, ∀ j, A+s+valley D 0 i e j ∉ F := by
  let x := B+K+1
  have hx : 1 ≤ x := by unfold x; omega
  have hd : 0 < 1600*x^6 := Nat.mul_pos (by decide) (Nat.pow_pos hx)
  have hu : 1600*x^6 < (40*x^3+1)*(40*x^3+1) := by
    nlinarith only [Nat.zero_le (x^3)]
  exact shift_available hd hu (stride_room hx (by unfold x; omega) (by unfold x; omega)) A

end ConvexGrowth
