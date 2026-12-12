import StateMaximum.TraceTails

/-!
For each outside row and designated position, assume only that this
single target is uniform given the preceding run. The exponential
estimate bounds the weighted sum from (30). Markov's inequality then
controls the total loss simultaneously for all outside rows.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

def lossScale (t m : ℕ) (a u : ℝ) :=
  ∑ i ∈ range m, ((m-i:ℕ):ℝ) * exp (a*((i:ℝ)+1) - u*(t+1))

def LossOK (N : ℝ) (h t m w : ℕ) (a u : ℝ) :=
  4 * (lossScale t m a u * (96*N)) ≤ (h:ℝ)*w

variable {α β γ : Type} [DecidableEq α] [Fintype α] {J : β → ℕ → α} {Ω : Finset β}
  {a u : ℝ} {D T t h m w : ℕ}

def lossTest (j : ℕ → α) (R : ℕ → α) (t m : ℕ) :=
  ∑ i ∈ range m, if ordinary j t (R i) ≤ i+1 then m-i else 0

theorem single_loss (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (ht : t ≤ T) (hh : 0 < h) (ho : LossOK (den α) h t m w a u)
    (R : β → ℕ → α) (uniform : ∀ i < m, Upper Ω (probe J t (fun x => R x i)) h t) :
    4 * (∑ x ∈ Ω, lossTest (J x) (R x) t m) ≤ w * Ω.card := by
  let f := fun i x => if ordinary (J x) t (R x i) ≤ i+1 then (1:ℝ) else 0
  have he : (∑ x ∈ Ω, (lossTest (J x) (R x) t m : ℝ)) =
      ∑ i ∈ range m, ((m-i:ℕ):ℝ) * (∑ x ∈ Ω, f i x) := by
    unfold lossTest
    simp only [Nat.cast_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold f
    split <;> simp
  have hu : (h:ℝ) * (∑ x ∈ Ω, (lossTest (J x) (R x) t m : ℝ)) ≤
      lossScale t m a u * (96 * den α * Ω.card) := by
    rw [he,mul_sum,lossScale,sum_mul]
    apply sum_le_sum
    intro i hi
    have hl := low_probe sc sample ht (uniform i (mem_range.mp hi)) (i+1)
    rw [Nat.cast_succ] at hl
    rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have hc : (4:ℝ) * (∑ x ∈ Ω, (lossTest (J x) (R x) t m : ℝ)) ≤ (w:ℝ) * Ω.card := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : (0:ℝ) < _)
    unfold LossOK at ho
    linarith only [hu,mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg Ω.card)]
  exact_mod_cast hc

theorem loss_tail (sc : Scales α D T a u) (sample : ∀ s < T, Upper Ω J D s)
    (ht : t ≤ T) (hh : 0 < h) (ho : LossOK (den α) h t m w a u)
    (F : Finset γ) (R : γ → β → ℕ → α)
    (uniform : ∀ p ∈ F, ∀ i < m, Upper Ω (probe J t (fun x => R p x i)) h t) :
    4 * (Ω.filter (fun x => F.card * w <
      ∑ p ∈ F, lossTest (J x) (R p x) t m)).card ≤ Ω.card := by
  let L := fun x => ∑ p ∈ F, lossTest (J x) (R p x) t m
  let bad := Ω.filter (fun x => F.card * w < L x)
  have hu := sum_le_sum (s := F) (fun p hp =>
    single_loss sc sample ht hh ho (R p) (uniform p hp))
  rw [← mul_sum,sum_comm,sum_const,smul_eq_mul] at hu
  have hs : bad.card * (F.card*w + 1) ≤ ∑ x ∈ Ω, L x := by
    have he : bad.card * (F.card*w + 1) = ∑ _x ∈ bad, (F.card*w + 1) := by simp
    rw [he]
    refine le_trans ?_ (sum_le_sum_of_subset (show bad ⊆ Ω from filter_subset _ _))
    apply sum_le_sum
    intro x hx
    exact (mem_filter.mp hx).2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < F.card*w+1 by omega)
  calc
    _ = 4 * (bad.card * (F.card*w + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
    _ ≤ _ := hu
    _ = Ω.card * (F.card*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

end StateMaximum.Allocation
