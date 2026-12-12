import Ising.Local

/-! The distinguished vertex itself may lie on a disjoint second negative
cycle. Only the graph after deleting the distinguished vertex matters. -/
noncomputable section
namespace Ising.Data
open Finset
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Data V A) (t : A → Bool) (F : Finset A) (x : V) (i : Bool)

@[simp] theorem ratio_empty : G.defectRatio t F ∅ = 1 := by
  rw [defectRatio,cost,edgePart_empty,← avg_empty (G.lift t),avg_one,empty_Z,
    one_mul,Contact.far_empty,ratio,Z_inv]

omit [DecidableEq A] in
theorem remaining_good (D : Finset A) (k : ℕ) : Good k (G.remaining t F D x i) := by
  unfold remaining
  split
  · exact Good.zero
  · exact ((G.lift t).bounds k).good _ _

theorem upper_response (k : ℕ) :
    Good k ((∑ T ∈ F.powerset, G.defectRatio t F T * G.g F x) -
      (G.lift t).g (both F) (x,i)) := by
  have he : (∑ T ∈ F.powerset, G.defectRatio t F T * G.g F x) -
      (G.lift t).g (both F) (x,i) =
      ∑ T ∈ F.powerset.erase ∅, G.defectRatio t F T * G.remaining t F T x i := by
    have hh := G.response_expansion t F x i
    simp only [mul_sub,sum_sub_distrib] at hh
    rw [← add_sum_erase _ _ (show ∅ ∈ F.powerset by simp),ratio_empty,one_mul]
    linear_combination -hh
  rw [he]
  exact Good.sum _ fun T _ => (G.defectRatio_good t F T k).mul (G.remaining_good t F x i T k)

def upper (U : Finset A) : S :=
  ∑ T ∈ (G.contact.far F U).powerset, G.defectRatio t (G.contact.far F U) T * G.reduced F x U

theorem upper_good (U : Finset A) (k : ℕ) :
    Good k (G.upper t F x U - G.remaining t F U x i) := by
  unfold upper remaining reduced Avoid
  by_cases h : ∃ a ∈ U, G.incident a x
  · simp only [h,not_true_eq_false,↓reduceIte,mul_zero,sum_const_zero,sub_zero]
    exact Good.zero
  · simp only [h,not_false_eq_true,↓reduceIte]
    exact G.upper_response t _ x i k

theorem regroup_allowance :
    (∑ U ∈ F.powerset.erase ∅, G.defectRatio t F U * (G.g F x - G.upper t F x U)) =
      ∑ D ∈ F.powerset.erase ∅, G.allowance t F x D := by
  simp only [allowance,mul_sub,sum_sub_distrib]
  congr 1
  simp only [upper,Finset.mul_sum]
  rw [G.contact.regroup F (fun U T =>
    G.defectRatio t F U * (G.defectRatio t (G.contact.far F U) T * G.reduced F x U))]
  refine sum_congr rfl fun D hD => sum_congr rfl fun U hU => ?_
  have hd := mem_powerset.mp (mem_erase.mp hD).2
  have hu := (mem_erase.mp hU).2
  have ht := (G.contact.far_of_piece hd hu).2
  rw [← mul_assoc,← G.ratio_mul t ht,union_sdiff_of_subset (Contact.mem_pieces.mp hu).1]

/-- A universal lower bound. In particular every term of this lower
bound has nonnegative coefficients under LocalIntersection. -/
theorem regroup_bound (k : ℕ) :
    Good k ((G.lift t).g (both F) (x,i) - G.g F x -
      ∑ D ∈ F.powerset.erase ∅, G.allowance t F x D) := by
  rw [G.response_expansion t F x i,← regroup_allowance,← sum_sub_distrib]
  apply Good.sum
  intro U _
  rw [← mul_sub,sub_sub_sub_cancel_left]
  exact (G.defectRatio_good t F U k).mul (G.upper_good t F x i U k)

/-- Rootwise coefficient comparison (LT) if the signed base with x
removed contains no two vertex-disjoint negative cycles. -/
theorem LT_local (h : G.LocalIntersection t F x) (k : ℕ) :
    G.q F x k ≤ (G.lift t).q (both F) (x,i) k := by
  have hg := Good.sum (F.powerset.erase ∅) (fs:=G.allowance t F x)
    fun _ hD => G.allowance_good t F x h (mem_powerset.mp (mem_erase.mp hD).2) k
  have hn := (G.regroup_bound t F x i k).add hg
  rw [sub_add_cancel] at hn
  apply sub_nonneg.mp
  unfold q
  rw [← map_sub]
  exact hn k le_rfl

end Ising.Data
