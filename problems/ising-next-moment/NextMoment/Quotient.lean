import NextMoment.Representation
import Mathlib.Algebra.GeomSum

/-! Formal division to any prescribed finite order. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {X : Type*} [DecidableEq X] [DecidableEq I] {l : V → X} {M₁ : Gas (X × I)}
  {b : X → ℝ} {w : E → ℝ} {a : X}

variable {M₀ : Gas (X × Unit)} [Fintype X] [Fintype I] [Fintype V] {d : ℕ}
open MvPolynomial

def divide (P Q : MvPolynomial X ℝ) (d : ℕ) :=
  P * ∑ j ∈ range (d+1), (1-Q)^j

theorem divide_mul (P Q : MvPolynomial X ℝ) (d : ℕ) :
    divide P Q d * Q = P - P * (1-Q)^(d+1) := by
  have he := geom_sum_mul_neg (1-Q) (d+1)
  rw [sub_sub_cancel] at he
  rw [divide,mul_assoc,he,mul_sub,mul_one]

theorem nil_jet {P : MvPolynomial X ℝ} (h : constantCoeff P = 0)
    (l : V → X) (ht : T.card < d) : jet l (P^d) T = 0 := by
  induction d generalizing T with
  | zero => omega
  | succ d ih =>
    rw [pow_succ,jet_mul,conv]
    apply sum_eq_zero
    intro S hs
    by_cases he : S = T
    · simp [he,h]
    have hn := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,he⟩)
    rw [ih (by omega : S.card < d),zero_mul]

theorem jet_divide_mul {Q : MvPolynomial X ℝ} (h : constantCoeff Q = 1)
    (P : MvPolynomial X ℝ) (l : V → X) (ht : T.card ≤ d) :
    jet l (divide P Q d * Q) T = jet l P T := by
  rw [divide_mul,jet_sub,sub_eq_self,jet_mul,conv]
  apply sum_eq_zero
  intro S _
  have hn : (T \ S).card < d+1 := Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans ht)
  rw [nil_jet (by simp [h] : constantCoeff (1-Q) = 0) _ hn,mul_zero]

theorem conv_cancel {f g k : Finset V → ℝ} (h : k ∅ = 1)
    (ht : ∀ S ⊆ T, conv f k S = conv g k S) : f T = g T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hT := ht T (Subset.refl T)
    unfold conv at hT
    have mem : T ∈ T.powerset := mem_powerset.mpr (Subset.refl _)
    have hsum : (∑ S ∈ T.powerset.erase T, f S * k (T \ S)) =
        ∑ S ∈ T.powerset.erase T, g S * k (T \ S) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hn,hm⟩ := mem_erase.mp hS
      have hs := mem_powerset.mp hm
      rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩) (fun W hw => ht W (hw.trans hs))]
    rw [← sum_erase_add _ _ mem,← sum_erase_add _ (fun S => g S * k (T \ S)) mem,hsum,
      add_right_inj] at hT
    simpa [h] using hT

def ratio (M₁ : Gas (X × I)) (M₀ : Gas (X × Unit)) (a : X) (x : I) (b : X → ℝ) (d : ℕ) :=
  divide (numerator M₁ M₀ a x b) (denominator M₁ M₀ b) d

theorem ratio_jet (h : G.Represents A l w M₁ a b (insert G.a T))
    (h₀ : G.base.Represents A l w M₀ a b (insert G.a T)) (ha : G.a ∉ T)
    (ht : T.card ≤ d) :
    jet l (ratio M₁ M₀ a G.x b d) T = G.defect A (b ∘ l) w (insert G.a T) := by
  have hh : constantCoeff (denominator M₁ M₀ b) = 1 := by
    simp [denominator,Gas.Z,Gas.constant_part]
  refine conv_cancel (f := jet l (ratio M₁ M₀ a G.x b d))
    (g := fun S => G.defect A (b ∘ l) w (insert G.a S)) (k := jet l (denominator M₁ M₀ b))
    (by simp [hh]) ?_
  intro S hs
  have hsub := insert_subset_insert G.a hs
  rw [← jet_mul,ratio,jet_divide_mul hh _ _ ((card_le_card hs).trans ht)]
  exact numerator_jet (h.mono hsub) (h₀.mono hsub) (not_mem_mono hs ha)

end Cover
end
end NextMoment
