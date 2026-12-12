import Ising.Tower

/-!
When even the undeleted graph has no two disjoint negative cycles
we obtain numerator bounds as well. These are the two ingredients in
the transfer-matrix extension in the paper.
-/
noncomputable section
namespace Ising.Data
open Finset
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Data V A) (t : A → Bool) (F : Finset A) (x : V) (i : Bool)

def relative := (G.lift t).Z (both F) * ((G.Z F)⁻¹)^2

omit [DecidableEq A] in
theorem relative_inverse :
    G.relative t F * (G.Z F ^ 2 * ((G.lift t).Z (both F))⁻¹) = 1 := by
  rw [relative]
  calc
    _ = ((G.Z F)⁻¹ * G.Z F)^2 * ((G.lift t).Z (both F) * ((G.lift t).Z (both F))⁻¹) := by ring
    _ = _ := by rw [inv_Z,Z_inv,one_pow,mul_one]

theorem relative_defect {D : Finset A} (h : G.Balanced t (G.contact.far F D)) :
    G.relative t F * G.defectRatio t F D =
      G.cost t F D * (G.ratio (G.contact.far F D) F)^2 := by
  rw [relative,defectRatio,ratio,ratio,G.balanced_Z h]
  calc
    _ = G.cost t F D * (G.Z (G.contact.far F D) * (G.Z F)⁻¹)^2 *
        ((G.lift t).Z (both F) * ((G.lift t).Z (both F))⁻¹) := by ring
    _ = _ := by rw [Z_inv,mul_one]

theorem relative_good {D : Finset A} (h : G.Intersecting t F)
    (hd : D ∈ F.powerset.erase ∅) (k : ℕ) :
    Good k (G.relative t F * G.defectRatio t F D) := by
  obtain ⟨hne,hD⟩ := mem_erase.mp hd
  rcases h D (mem_powerset.mp hD) with hb|hb
  · rw [defectRatio,G.balanced_cost hb hne F,zero_mul,mul_zero]
    exact Good.zero
  rw [G.relative_defect t F hb,pow_two]
  have hr := (G.bounds k).ratio (G.contact.far_sub F D)
  exact (G.cost_good t F D k).mul (hr.mul hr)

theorem loss_good (h : G.Intersecting t F) (k : ℕ) :
    Good k (1 - G.relative t F) := by
  have he := G.relative_inverse t F
  rw [G.quotient_expansion t F, mul_add, mul_one, Finset.mul_sum] at he
  rw [← he,add_sub_cancel_left]
  exact Good.sum _ fun _ hd => G.relative_good t F h hd k

theorem scaled_response (h : G.Intersecting t F) (k : ℕ) :
    Good k (G.relative t F * ((G.lift t).g (both F) (x,i) - G.g F x)) := by
  rw [G.response_expansion t F x i,Finset.mul_sum]
  apply Good.sum
  intro D hd
  rw [← mul_assoc]
  have hr := G.relative_good t F h hd k
  obtain ⟨hne,hD⟩ := mem_erase.mp hd
  rcases h D (mem_powerset.mp hD) with hb|hb
  · rw [defectRatio,G.balanced_cost hb hne F,zero_mul,mul_zero,zero_mul]
    exact Good.zero
  apply hr.mul
  unfold remaining
  split
  · rw [sub_zero]; exact (G.bounds k).good _ _
  · rw [G.balanced_g hb]
    exact (G.bounds k).state (G.contact.far_sub F D) x

end Ising.Data
