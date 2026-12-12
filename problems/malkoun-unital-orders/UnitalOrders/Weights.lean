import UnitalOrders.Ratios

/-! # Admissible weights and oppositely ordered test vectors -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
structure Admissible (p w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  decreasing : ∀ ⦃i j⦄, p i ≤ p j → w j ≤ w i
  increasing : ∀ ⦃i j⦄, p i ≤ p j → p i * w i ≤ p j * w j

theorem admissible_delete [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    Admissible p (fun i => elt (univ.erase i) k p) := by
  refine ⟨fun _ => elt_nonneg _ _ hp,fun _ _ h => marginals hp h k,?_⟩
  intro i j h
  by_cases hij : i = j
  · subst j; exact le_rfl
  cases k with
  | zero => simpa
  | succ k =>
    let s := (univ.erase i).erase j
    have hi : i ∉ s := by simp [s]
    have hj : j ∉ s := by simp [s]
    have ei : insert i s = univ.erase j := by
      unfold s
      rw [erase_right_comm, insert_erase (by simp [hij])]
    have ej : insert j s = univ.erase i := insert_erase (by simp [Ne.symm hij])
    rw [← ei,← ej,elt_insert hi,elt_insert hj]
    linarith only [mul_le_mul_of_nonneg_right h (elt_nonneg s (k+1) hp)]

/-- Diagonal data for the lifted sum of squares. -/
def Opposite (x y : ι → ℝ) := ∀ i j, (x i - x j) * (y i - y j) ≤ 0

theorem tests {p w : ι → ℝ} (hp : ∀ i, 0 < p i) (hw : Admissible p w) :
    ∃ x : ι → ℝ, (∀ i, p i * x i ^ 2 = w i) ∧ Opposite x (fun i => p i * x i) := by
  let x (i : ι) := Real.sqrt (w i / p i)
  have he (i : ι) : p i * x i ^ 2 = w i := by
    rw [show x i ^ 2 = w i / p i from Real.sq_sqrt (div_nonneg (hw.nonneg i) (hp i).le),
      mul_div_cancel₀ _ (hp i).ne']
  have hy (i : ι) : p i * x i = Real.sqrt (p i * w i) := by
    have h : 0 ≤ p i * x i := mul_nonneg (hp i).le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq h, mul_pow, ← he i]
    ring_nf
  refine ⟨x,he,?_⟩
  have cmp (i j : ι) (h : p i ≤ p j) : (x i - x j) * (p i * x i - p j * x j) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (div_le_div₀ (hw.nonneg i)
        (hw.decreasing h) (hp i) h))
    · rw [hy,hy]
      exact sub_nonpos.mpr (Real.sqrt_le_sqrt (hw.increasing h))
  intro i j
  rcases le_total (p i) (p j) with h|h
  · exact cmp i j h
  · rw [← neg_sub (x j), ← neg_sub (p j * x j),neg_mul_neg]
    exact cmp j i h

end
end UnitalOrders
