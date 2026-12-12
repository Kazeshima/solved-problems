import NextMoment.Classes

/-! The deletion injection works separately within each class. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) (t : Bool)

theorem rate_pos (v : V) : 0 < G.rate (G.vertex P A) v t := by
  unfold rate
  split <;> exact G.vertex_pos P A _

theorem charge_weight (e : E) :
    (∑ D ∈ (G.group A U t).filter (fun D => e ∈ G.charge U D t), G.wt P A U D) ≤
      P.prob e * ∑ D ∈ G.group A U t, G.wt P A U D := by
  classical
  let R := (G.group A U t).filter (fun D => e ∈ G.charge U D t)
  let Y := (G.group A U t).filter (fun D => e ∉ G.charge U D t)
  let f := fun D : Finset E => D.erase e
  have he (D) (hd : D ∈ R) := charge_sub t (mem_filter.mp hd).2
  have sub : R.image f ⊆ Y := by
    intro L hl
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hl
    obtain ⟨old,now⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨charge_delete old now,fun h => not_mem_erase e D (charge_sub t h)⟩
  have inj : Set.InjOn f ↑R := by
    intro D hd B hb eq
    exact (insert_erase (he D hd)).symm.trans ((congrArg (insert e) eq).trans (insert_erase (he B hb)))
  let w := G.wt P A U
  have hr : (∑ D ∈ R, w D) ≤ P.tau e * ∑ D ∈ Y, w D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (f := w) (fun _ _ _ => (G.wt_pos P A U _).le))
      (P.tau_pos e).le)
    rw [sum_image inj,mul_sum]
    exact (sum_congr rfl fun D hd => G.wt_erase P A U (he D hd)).le
  have hh := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (P.prob_lt e).le)
  rw [mul_right_comm (P.tau e),P.odds] at hh
  have split : (∑ D ∈ R, w D) + (∑ D ∈ Y, w D) = ∑ D ∈ G.group A U t, w D :=
    sum_filter_add_sum_filter_not _ (fun D => e ∈ G.charge U D t) _
  change (∑ D ∈ R, w D) ≤ P.prob e * ∑ D ∈ G.group A U t, w D
  rw [← split]
  linarith

theorem weighted_charge (u : V) :
    (∑ D ∈ G.group A U t, G.wt P A U D * (G.star (G.charge U D t) u).card) ≤
    (∑ i ∈ G.star (G.available A t) u, P.prob i) * ∑ D ∈ G.group A U t, G.wt P A U D := by
  classical
  have eq (D) (hD : D ∈ G.group A U t) :
      G.wt P A U D * (G.star (G.charge U D t) u).card =
      ∑ i ∈ G.star (G.available A t) u, if i ∈ G.charge U D t then G.wt P A U D else 0 := by
    have same : (G.star (G.available A t) u).filter (· ∈ G.charge U D t) = G.star (G.charge U D t) u := by
      ext i
      rw [mem_filter,mem_star,mem_star]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨charge_available t (mem_group.mp hD).1 h.1,h.2⟩,h.1⟩
    rw [← sum_filter,same,sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl eq,sum_comm,sum_mul]
  exact sum_le_sum (fun i _ => by simpa only [sum_filter] using G.charge_weight P A U t i)

theorem weighted_relief :
    (∑ D ∈ G.group A U t, G.wt P A U D * G.relief (G.vertex P A) U D t) ≤
    (∑ v ∈ U.erase G.a, G.rate (G.vertex P A) v t * ∑ i ∈ G.star (G.available A t) v, P.prob i) *
      ∑ D ∈ G.group A U t, G.wt P A U D := by
  unfold relief
  rw [sum_congr (s₁ := G.group A U t) rfl (fun D _ => mul_sum _ _ (G.wt P A U D))]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro v _
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (G.weighted_charge P A U t v)
    (G.rate_pos P A t v).le)
  rw [mul_sum]
  exact (sum_congr rfl fun D _ => mul_left_comm _ _ _).le

end Cover
end
end NextMoment
