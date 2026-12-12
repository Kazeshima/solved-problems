import SparseWH.Cell

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {n : ℕ} {R : Type} [Fintype R]
variable {w : R → ℂ} {U : R → Operator n}

theorem diagonal_complete (h : ∀ X, mixture w U X = channel X) (hc : Fintype.card R = target n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {S : Finset R} (hS : S.card=n) (hd : ∀ i ∈ S, Diagonal (U i))
    {i : R} (hi : i ∉ S) (a) : U i a a = 0 := by
  have he := cell_total h hc hu a a
  rw [if_pos rfl] at he
  let m := fun j => Complex.normSq (U j a a)
  have he' : ∑ j, m j = (n:ℝ) := by dsimp [m]; linarith
  have e : ∑ j ∈ S, m j = (n:ℝ) := by
    rw [sum_congr rfl fun j hj => diag_mass (hu j) (hd j hj) a]
    simp [hS]
  rw [← sum_sdiff (subset_univ S),e,add_eq_right] at he'
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp he'
  exact Complex.normSq_eq_zero.mp (hz _ (mem_sdiff.mpr ⟨mem_univ i,hi⟩))

/-- The diagonal-class restriction forces four even if the remaining
    unitaries are chosen arbitrarily and the weights are unrestricted. -/
theorem diagonal_lower (hn : 1 < n) (ho : n%2=1)
    (h : ∀ X, mixture w U X = channel X) (hc : Fintype.card R = target n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {S : Finset R} (hS : S.card=n) (hd : ∀ i ∈ S, Diagonal (U i)) :
    ∃ i a, 4 ≤ width (U i a) := by
  have hh : ∃ i, i ∉ S := by
    by_contra! h'
    have he := card_le_card (show univ ⊆ S from fun i _ => h' i)
    rw [card_univ,hc,hS,target] at he
    have := Nat.mul_lt_mul_of_pos_left (show 2 < n+1 by omega) (show 0<n by omega)
    have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
    omega
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,hollow_lower ho (hu i) (forced_symmetry h hc i) (diagonal_complete h hc hu hS hd hi)⟩

end SparseWH
