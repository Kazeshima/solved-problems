import Mathlib.Algebra.BigOperators.Field
import FiniteCoupling.Penalty
import FiniteCoupling.Chord

/-! The two families of projected interactions have coefficients proportional
to the first and second harmonics in x. The second family is empty at X=2. -/

noncomputable section
namespace FiniteCoupling

variable {n m : ℕ} {S : Type} [Fintype S]

def volume (n m : ℕ) := side n * side m

def gapSize (n m : ℕ) := 16 / (max (side n) (side m))^3

theorem volume_pos (n m : ℕ) : 0 < volume n m := mul_pos (side_pos n) (side_pos m)

theorem gapSize_pos (n m : ℕ) : 0 < gapSize n m := by
  unfold gapSize
  have hn := side_pos n
  exact div_pos (by norm_num) (pow_pos (lt_max_of_lt_left hn) _)

def weight (n : ℕ) (σ : S → Fin m) : (Fin m ⊕ S) → Fin n → ℝ
  | .inl r, p => chord 1 p * chord 1 r / (2 * volume n m)
  | .inr s, p => chord 2 p * chord 1 (σ s) / (2 * volume n m)

private theorem row_weight {k : ℕ} (hk : 0 < k) (hle : k ≤ n) (r : Fin m) :
    gapSize n m ≤ ∑ p : Fin n, chord k p * chord 1 r / (2 * volume n m) := by
  rw [← Finset.sum_div,← Finset.sum_mul,chord_sum hk hle]
  have hn := side_pos n
  have hm := side_pos m
  calc
    gapSize n m ≤ 16 / side m ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hm _)
        (pow_le_pow_left₀ hm.le (le_max_right _ _) _)
    _ = (16 / side m ^ 2) / side m := by field_simp; ring
    _ ≤ chord 1 r / side m := div_le_div_of_nonneg_right (chord_floor r) hm.le
    _ = 2 * side n * chord 1 r / (2 * volume n m) := by unfold volume; field_simp; ring

theorem weight_cut (hn : 0 < n) (hm : 0 < m) (σ : S → Fin m) (hs : ∀ _ : S, 2 ≤ n) :
    Cut (weight n σ) (gapSize n m) := by
  have hv := volume_pos n m
  have hnn (i) (p) : 0 ≤ weight n σ i p := by
    rcases i with r|s <;> exact div_nonneg
      (mul_nonneg (chord_nonneg _) (chord_nonneg _)) (by positivity)
  refine ⟨hnn,?_,?_⟩
  · intro i
    rcases i with r|s
    · exact row_weight (k := 1) (by decide) hn r
    · exact row_weight (k := 2) (by decide) (hs s) (σ s)
  · intro p q _
    have hp := side_pos n
    have hq := side_pos m
    rw [Fintype.sum_sum_type]
    calc
      gapSize n m ≤ 16 / side n ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hp _)
          (pow_le_pow_left₀ hp.le (le_max_left _ _) _)
      _ = ∑ r : Fin m, (16 / side n ^ 2)*chord 1 r / (2*volume n m) := by
        rw [← Finset.sum_div,← Finset.mul_sum,chord_sum (k := 1) (by decide) hm]
        unfold volume
        field_simp; ring
      _ ≤ ∑ r : Fin m, min (weight n σ (.inl r) p) (weight n σ (.inl r) q) := by
        apply Finset.sum_le_sum
        intro r _
        apply le_min <;> exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (chord_floor _) (chord_nonneg _)) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ =>
        le_min (hnn _ _) (hnn _ _))

end FiniteCoupling
