import NextMoment.Slack

/-! The two types contribute with multipliers one and two, respectively. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) (t : Bool)

theorem weighted_type (hm : G.Minimum U) :
    2 * G.groupMargin P A U t * G.groupMass P A U t ≤ G.groupNext P A U t := by
  let b := G.vertex P A
  let w := G.wt P A U
  have lo : ∀ v ∈ U, 0 ≤ b v ∧ b v ≤ 1 :=
    fun v _ => ⟨(G.vertex_pos P A v).le,G.vertex_le P A v⟩
  let z := scale t * (1-b G.a) + ∑ v ∈ U.erase G.a, (1-b v)
  let r := ∑ v ∈ U.erase G.a, G.rate b v t * ∑ i ∈ G.star (G.available A t) v, P.prob i
  have price (D) (hd : D ∈ G.group A U t) :
      4*z * w D - 2 * (w D * G.relief b U D t) ≤
      w D * (4 * (U.card + 1 : ℝ) - G.cost b U D) := by
    obtain ⟨_,h,hc⟩ := mem_group.mp hd
    have hh := group_cost h hm hc b lo
    have hw : 0 ≤ w D := (G.wt_pos P A U D).le
    change G.cost b U D ≤ _ - 4*z + _ at hh
    linarith only [mul_le_mul_of_nonneg_left hh hw]
  have hex : (∑ D ∈ G.group A U t, w D * G.relief b U D t) ≤
      r * ∑ D ∈ G.group A U t, w D := G.weighted_relief P A U t
  have eq : G.groupMargin P A U t = 2*z-r := by
    unfold groupMargin slack z
    rw [sum_sub_distrib,← mul_sum]
    change 2 * scale t * (1-b G.a) + (2 * (∑ v ∈ U.erase G.a, (1-b v)) - r) = _
    ring
  apply le_trans _ (sum_le_sum price)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,eq]
  change 2 * (2*z-r) * (∑ D ∈ G.group A U t, w D) ≤ _
  linarith only [hex]

theorem type_strict (hm : G.Minimum U) (hn : (G.group A U t).Nonempty) :
    4 * (1-G.vertex P A G.a) * scale t * G.groupMass P A U t <
      G.groupNext P A U t := by
  have ht := G.groupMargin_lt P A U t hn
  have hp : 0 < G.groupMass P A U t := sum_pos (fun D _ => G.wt_pos P A U D) hn
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [ht]) hp)
    (G.weighted_type P A U t hm)

theorem type_bound (hm : G.Minimum U) :
    4 * (1-G.vertex P A G.a) * scale t * G.groupMass P A U t ≤
      G.groupNext P A U t := by
  by_cases hn : (G.group A U t).Nonempty
  · exact (G.type_strict P A U t hm hn).le
  simp [groupMass,groupNext,not_nonempty_iff_eq_empty.mp hn]

theorem partition_sum (w : Finset E → ℝ) :
    (∑ D ∈ G.group A U true, w D) + (∑ D ∈ G.group A U false, w D) =
      ∑ D ∈ G.family A U, w D := by
  classical
  simpa only [group,InClass,if_true,Bool.false_eq_true,if_false] using
    sum_filter_add_sum_filter_not (G.family A U) (G.Cyclic U) w

theorem refined (hm : G.Minimum U) (hne : (G.family A U).Nonempty) :
    4 * (1-G.vertex P A G.a) * (G.mass P A U + G.groupMass P A U true) <
      G.nextTerm P A U := by
  have total : G.groupMass P A U true + G.groupMass P A U false = G.mass P A U :=
    G.partition_sum A U _
  have cost : G.groupNext P A U true + G.groupNext P A U false = G.nextTerm P A U :=
    G.partition_sum A U _
  rw [← total,← cost]
  obtain ⟨D,hd⟩ := hne
  obtain ⟨hs,h⟩ := (mem_family A).mp hd
  by_cases ht : G.Cyclic U D
  · have h1 := G.type_strict P A U true hm ⟨D,mem_group.mpr ⟨hs,h,ht⟩⟩
    have h2 := G.type_bound P A U false hm
    simp [scale] at h1 h2
    linarith only [h1,h2]
  · have h1 := G.type_bound P A U true hm
    have h2 := G.type_strict P A U false hm ⟨D,mem_group.mpr ⟨hs,h,ht⟩⟩
    simp [scale] at h1 h2
    linarith only [h1,h2]

end Cover
end
end NextMoment
