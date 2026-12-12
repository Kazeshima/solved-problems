import UnitalOrders.Spectral
import UnitalOrders.Remainder

/-! # Comparison, trace-sensitive bounds, and strictness -/

open Finset SingularTrace SingularTrace.Coeff
namespace UnitalOrders
noncomputable section

variable {ι : Type*}
variable [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}

omit [DecidableEq ι] in
theorem Supports.total (s : Supports p q) : ∑ i, q i ≤ ∑ i, p i := by
  obtain ⟨σ,hσ⟩ := s (fun _ => 1) ⟨fun _ => zero_le_one,fun _ _ _ => le_rfl,
    fun _ _ h => by simpa using h⟩
  simpa only [mul_one,Equiv.sum_comp σ q] using hσ

theorem Supports.marginal (s : Supports p q) (hp : ∀ i, 0 < p i) (k : ℕ) :
    ∃ σ : Equiv.Perm ι, flux univ p (fun i => q (σ i)) (k+1) ≤ 0 := by
  obtain ⟨σ,hσ⟩ := s _ (admissible_delete (fun i => (hp i).le) k)
  refine ⟨σ,?_⟩
  simp only [flux,sub_mul,sum_sub_distrib,sub_nonpos]
  exact hσ

theorem Supports.orders (s : Supports p q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (k : ℕ) :
    elt univ k q ≤ elt univ k p := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k+1 ≤ (univ : Finset ι).card
    · obtain ⟨σ,hσ⟩ := s.marginal hp k
      rw [elt_permute σ]
      exact tangent hk hp (fun i => hq (σ i)) hσ
    · have h : powersetCard (k+1) (univ : Finset ι) = ∅ :=
        not_nonempty_iff_eq_empty.mp (mt powersetCard_nonempty.mp hk)
      simp [elt,h]

theorem Supports.log_bound (s : Supports p q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {k : ℕ} (hk : k+1 ≤ (univ : Finset ι).card) {t : ℝ} (ht : t = (∑ i, q i) / ∑ i, p i) :
    Real.log (elt univ (k+1) q / elt univ (k+1) p) ≤ Real.log t + 1 - t := by
  obtain ⟨σ,hσ⟩ := s.marginal hp k
  rw [elt_permute σ]
  exact log_ratio_bound hk hp (fun i => hq (σ i)) hσ
    (by simpa only [Equiv.sum_comp σ q] using ht)

theorem Supports.strict (s : Supports p q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {k : ℕ} (hk : k+1 ≤ (univ : Finset ι).card) (hn : ∑ i, q i ≠ ∑ i, p i) :
    elt univ (k+1) q < elt univ (k+1) p := by
  have tx : 0 < ∑ i, p i := by rw [← elt_one]; exact elt_pos (by omega) hp
  have ty : 0 < ∑ i, q i := by rw [← elt_one]; exact elt_pos (by omega) hq
  have v := s.log_bound hp hq hk rfl
  have d := Real.log_lt_sub_one_of_pos (div_pos ty tx) (mt (div_eq_one_iff_eq tx.ne').mp hn)
  rw [Real.log_div (elt_pos hk hq).ne' (elt_pos hk hp).ne'] at v
  apply (Real.log_lt_log_iff (elt_pos hk hq) (elt_pos hk hp)).mp
  linarith only [v,d]

theorem Supports.bound (s : Supports p q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {k : ℕ} (hk : k+1 ≤ (univ : Finset ι).card) (h : 0 < k)
    {t : ℝ} (ht : t = (∑ i, q i) / ∑ i, p i) :
    elt univ (k+1) q / elt univ (k+1) p ≤ t * (1+(1-t)/k) ^ k := by
  have tx : 0 < ∑ i, p i := by rw [← elt_one]; exact elt_pos (by omega) hp
  have t1 : t ≤ 1 := ht.trans_le ((div_le_one tx).mpr s.total)
  have hc : 0 < (k : ℝ) := by exact_mod_cast h
  obtain ⟨σ,hσ⟩ := s.marginal hp k
  rw [elt_permute σ]
  apply calibrated hk hp (fun i => hq (σ i)) hσ
    (t := t) (by simpa only [Equiv.sum_comp σ q] using ht)
  · exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr t1) hc.le)
  · rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']

end
end UnitalOrders
