import Ising.Balanced

/-!
Insert the mean of the spins over one fibre. On a marked vertex the
observable vanishes identically. Off the support, the same cost as for
the unmarked partition function occurs.
-/
noncomputable section
namespace Ising.Data
open Finset
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Data V A) (t : A → Bool) (F D : Finset A) (x : V) (i : Bool)

def remaining : S :=
  if ∃ a ∈ D, G.incident a x then 0 else
    (G.lift t).g (both (G.contact.far F D)) (x,i)

theorem marked_pin :
    (G.lift t).avg (both (G.contact.far F D)) (G.edgePart t F D * pin x) * s⁻¹ =
    G.cost t F D * (G.lift t).Z (both (G.contact.far F D)) * G.remaining t F D x i := by
  let h := G.marked_edgePart t F D
  unfold remaining
  split
  next hx =>
    have hz : G.edgePart t F D * pin x = 0 := by
      funext ρ
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases he : ρ (x,true) = ρ (x,false)
      · rw [h.vanish hx ρ he,zero_mul]
      simp [pin,agr,he]
    rw [hz]; simp [avg]
  next hx =>
    have ho : G.outside D (pin x) := by
      intro y hy ρ u v
      have he : x ≠ y := by rintro rfl; exact hx hy
      simp [put,pin,he,Function.update_of_ne]
    rw [h.moment.2 _ _ (fun y hy => G.lift_free t F D hy) _ ho,
      G.avg_pin t _ x i,mul_assoc,mul_assoc (G.cost t F D),Z_g]
    rfl

omit [DecidableEq A] in
theorem weighted (B : Finset A) (p : Func V) :
    summation ((p * ∏ a ∈ B, G.bond t a) * pin x) =
    (G.lift t).avg (both B) (p * pin x) := by
  rw [mul_right_comm, G.summation_mul]
  rfl

theorem pinned_expansion :
    G.Z F ^ 2 * G.g F x =
    (G.lift t).Z (both F) * (G.lift t).g (both F) (x,i) +
      ∑ D ∈ F.powerset.erase ∅, G.cost t F D * (G.lift t).Z (both (G.contact.far F D)) *
        G.remaining t F D x i := by
  have he : G.Z F ^ 2 * G.g F x =
      summation ((∏ a ∈ F, G.bond (fun _ => false) a) * pin x) * s⁻¹ := by
    rw [pow_two,mul_assoc,Z_g,← mul_assoc,← G.trivial_M,
      ← G.avg_pin,mul_comm (∏ a ∈ F, _),G.summation_mul]
    rfl
  rw [he,G.decompose t F,Finset.sum_mul,sum_all_F,Finset.sum_mul,
    ← add_sum_erase _ _ (show ∅ ∈ F.powerset by simp),G.weighted t x,
    edgePart_empty,one_mul,Contact.far_empty,G.avg_pin t F x i,Z_g]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  rw [G.weighted t x, G.marked_pin t F D x i]

theorem response_expansion :
    (G.lift t).g (both F) (x,i) - G.g F x =
    ∑ D ∈ F.powerset.erase ∅, G.defectRatio t F D *
      (G.g F x - G.remaining t F D x i) := by
  have he := G.pinned_expansion t F x i
  rw [G.mass t F,add_mul,sum_mul] at he
  let H := G.lift t
  have hs : H.Z (both F) * (H.g (both F) (x,i) - G.g F x) =
      ∑ D ∈ F.powerset.erase ∅, G.cost t F D * H.Z (both (G.contact.far F D)) *
        (G.g F x - G.remaining t F D x i) := by
    simp only [H,mul_sub,sum_sub_distrib]
    linear_combination -he
  have hm := congrArg (fun y => y * (H.Z (both F))⁻¹) hs
  dsimp only at hm
  rw [mul_comm (H.Z _),mul_assoc,Z_inv,mul_one,sum_mul] at hm
  refine hm.trans (sum_congr rfl fun D _ => ?_)
  rw [defectRatio,ratio,← mul_assoc,mul_right_comm]

/-- Every pair of vertex-disjoint edge sets contains a balanced set.
Equivalently, no two negative cycles are vertex-disjoint. -/
def Intersecting : Prop :=
  ∀ D ⊆ F, G.Balanced t D ∨ G.Balanced t (G.contact.far F D)

/-- Rootwise coefficient comparison (LT) under the intersection condition. -/
theorem LT (h : G.Intersecting t F) (k : ℕ) :
    G.q F x k ≤ (G.lift t).q (both F) (x,i) k := by
  apply sub_nonneg.mp
  unfold q
  rw [← map_sub,G.response_expansion t F x i,map_sum]
  refine sum_nonneg fun D hD => ?_
  obtain ⟨hne,hsub⟩ := mem_erase.mp hD
  rcases h D (mem_powerset.mp hsub) with hb|hb
  · rw [defectRatio,G.balanced_cost hb hne F,zero_mul,zero_mul,map_zero]
  have hg : Good k (G.g F x - G.remaining t F D x i) := by
    unfold remaining
    split
    · rw [sub_zero]; exact (G.bounds k).good _ _
    · rw [G.balanced_g hb]
      exact (G.bounds k).state (G.contact.far_sub F D) x
  exact ((G.defectRatio_good t F D k).mul hg) k le_rfl

end Ising.Data
