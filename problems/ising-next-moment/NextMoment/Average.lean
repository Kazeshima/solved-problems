import NextMoment.Removal

/-! Strict positivity after summing all obstructions on the same vertices. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V)

theorem weighted_removable (u : V) :
    (∑ D ∈ G.family A U, G.wt P A U D * (G.star (G.removable U D) u).card) ≤
    (∑ i ∈ G.star A u, P.prob i) * ∑ D ∈ G.family A U, G.wt P A U D := by
  classical
  have eq (D) (hD : D ∈ G.family A U) :
      G.wt P A U D * (G.star (G.removable U D) u).card =
      ∑ i ∈ G.star A u, if i ∈ G.removable U D then G.wt P A U D else 0 := by
    have same : (G.star A u).filter (· ∈ G.removable U D) = G.star (G.removable U D) u := by
      ext i
      rw [mem_filter,mem_star,mem_star]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨((mem_family A).mp hD).1 (mem_removable.mp h.1).1,h.2⟩,h.1⟩
    rw [← sum_filter,same,sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl eq,sum_comm,sum_mul]
  exact sum_le_sum (fun i _ => by simpa only [sum_filter] using G.removal_mass P A U i)

theorem weighted_excess :
    (∑ D ∈ G.family A U, G.wt P A U D * G.excess (G.vertex P A) U D) ≤
    (∑ v ∈ U, G.vertex P A v * ∑ i ∈ G.star A v, P.prob i) *
      ∑ D ∈ G.family A U, G.wt P A U D := by
  unfold excess
  rw [sum_congr (s₁ := G.family A U) rfl (fun D _ => mul_sum U _ (G.wt P A U D))]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro v _
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (G.weighted_removable P A U v)
    (G.vertex_pos P A v).le)
  rw [mul_sum]
  exact (sum_congr rfl fun D _ => mul_left_comm _ _ _).le

def mass := ∑ D ∈ G.family A U, G.wt P A U D

def nextTerm :=
  ∑ D ∈ G.family A U, G.wt P A U D *
    (4 * (U.card + 1 : ℝ) - G.cost (G.vertex P A) U D)

def margin := ∑ v ∈ U, P.drift (G.star A v)

theorem aggregate (hm : G.Minimum U) :
    2 * G.margin P A U * G.mass P A U ≤ G.nextTerm P A U := by
  let b := G.vertex P A
  let w := G.wt P A U
  have lo : ∀ v ∈ U, 0 ≤ b v ∧ b v ≤ 1 :=
    fun v _ => ⟨(G.vertex_pos P A v).le,G.vertex_le P A v⟩
  let z := ∑ v ∈ U, (1-b v)
  let r := ∑ v ∈ U, b v * ∑ i ∈ G.star A v, P.prob i
  have price (D) (hd : D ∈ G.family A U) :
      4*z * w D - 2 * (w D * G.excess b U D) ≤
      w D * (4 * (U.card + 1 : ℝ) - G.cost b U D) := by
    have hh := split_bound ((mem_family A).mp hd).2 hm b lo
    have hw : 0 ≤ w D := (G.wt_pos P A U D).le
    change G.cost b U D ≤ _ - 4*z + _ at hh
    linarith only [mul_le_mul_of_nonneg_left hh hw]
  have hex : (∑ D ∈ G.family A U, w D * G.excess b U D) ≤
      r * ∑ D ∈ G.family A U, w D := G.weighted_excess P A U
  have eq : G.margin P A U = 2*z-r := by
    unfold margin Parameters.drift
    rw [sum_sub_distrib,← mul_sum]
    rfl
  apply le_trans _ (sum_le_sum price)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,eq]
  change 2 * (2*z-r) * (∑ D ∈ G.family A U, w D) ≤ _
  linarith

theorem mass_pos (hne : (G.family A U).Nonempty) : 0 < G.mass P A U :=
  sum_pos (fun D _ => G.wt_pos P A U D) hne

theorem margin_pos (hne : (G.family A U).Nonempty) : 0 < G.margin P A U := by
  obtain ⟨D,hd⟩ := hne
  obtain ⟨hs,h⟩ := (mem_family A).mp hd
  exact sum_pos (fun v hv => P.drift_pos ((h.touched hv).mono (star_mono hs))) ⟨G.a,h.root⟩

theorem nextTerm_pos (hm : G.Minimum U) (hne : (G.family A U).Nonempty) :
    0 < G.nextTerm P A U :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (G.margin_pos P A U hne))
    (G.mass_pos P A U hne)) (G.aggregate P A U hm)

end Cover
end
end NextMoment
