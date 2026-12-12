import MirrorSchur.Spectrum

/-! # An elementary symmetric sum and its coordinate marginals -/

namespace SingularTrace
noncomputable section

open Finset
namespace Coeff

variable {ι : Type*} [DecidableEq ι]

def elt (s : Finset ι) (k : ℕ) (u : ι → ℝ) :=
  ∑ t ∈ powersetCard k s, ∏ i ∈ t, u i

omit [DecidableEq ι] in
@[simp] theorem elt_zero (s : Finset ι) (u : ι → ℝ) : elt s 0 u = 1 := by
  simp [elt]

omit [DecidableEq ι] in
theorem elt_nonneg (s : Finset ι) (k : ℕ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ elt s k u :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hu i

theorem elt_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (k : ℕ) (u : ι → ℝ) :
    elt (insert i s) (k+1) u = elt s (k+1) u + u i * elt s k u := by
  have hn {t : Finset ι} {m : ℕ} (ht : t ∈ powersetCard m s) : i ∉ t :=
    fun h => hi ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (powersetCard (k+1) s) ((powersetCard k s).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht hv
    obtain ⟨v, _, rfl⟩ := mem_image.mp hv
    exact hn ht (mem_insert_self _ _)
  have he : Set.InjOn (insert i) (↑(powersetCard k s) : Set (Finset ι)) := by
    intro x hx y hy e
    simpa only [erase_insert (hn hx), erase_insert (hn hy)] using congrArg (fun t => t.erase i) e
  rw [elt, powersetCard_succ_insert hi, sum_union hd, sum_image he, elt, elt, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (hn ht)

theorem marginals [Fintype ι] {i j : ι} {u : ι → ℝ} (hu : ∀ l, 0 ≤ u l)
    (h : u i ≤ u j) (k : ℕ) :
    elt (univ.erase j) k u ≤ elt (univ.erase i) k u := by
  by_cases hij : i = j
  · subst j; exact le_rfl
  cases k with
  | zero => simp
  | succ k =>
    let s := (univ.erase i).erase j
    have hi : i ∉ s := by simp [s]
    have hj : j ∉ s := by simp [s]
    have ei : insert i s = univ.erase j := by
      unfold s
      rw [erase_right_comm, insert_erase (by simp [hij])]
    have ej : insert j s = univ.erase i := insert_erase (by simp [Ne.symm hij])
    rw [← ei, ← ej, elt_insert hi, elt_insert hj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (elt_nonneg _ _ hu))

end Coeff
end
end SingularTrace
