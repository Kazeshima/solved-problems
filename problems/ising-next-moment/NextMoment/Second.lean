import NextMoment.Leading

/-! The term one order above the first nonzero difference, before the change of variable. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open MvPolynomial
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

theorem doubles_sum_eq (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :
    2 * (∑ m ∈ doubles G.a d, coeff m (G.response A P d)) =
      G.totalNext P A d - 4 * (d+1 : ℝ) * G.totalMass P A d := by
  rw [double_sum,totalMass,totalNext,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro U hu
  obtain ⟨hc,ha⟩ := mem_regions.mp hu
  rw [mul_sum]
  have hh (v) (hv : v ∈ U) := response_repeat P A hc.le ha hv
  rw [sum_congr rfl hh,sum_neg_distrib,G.weighted_split,hc,neg_sub]

theorem First.second (h : G.First A d) :
    2 * PowerSeries.coeff ℝ d (G.diagonal P A d) =
      2 * G.totalMass P A (d+1) + G.totalNext P A d -
        4 * (d+1 : ℝ) * G.totalMass P A d := by
  have he (m) (hm : m ∈ singles G.a (d+1) ∪ doubles G.a d) : m.degree = d := by
    rcases mem_union.mp hm with hs|ht
    · exact Nat.succ.inj (singles_spec.mp hs).1
    · exact (doubles_spec.mp ht).1
  have hk (m) (hm : m ∈ (G.response A P d).support) (hd : m.degree = d) :
      m ∈ singles G.a (d+1) ∪ doubles G.a d := by
    have hh := h.foot P hm hd.le
    have hf := footprint_bound G.a m
    by_cases hn : (footprint G.a m).card = d
    · exact mem_union_right _ (doubles_spec.mpr ⟨hd,hn⟩)
    · exact mem_union_left _ (singles_spec.mpr ⟨by omega,by omega⟩)
  rw [diagonal,uniform_coeff _ _ _ he hk,sum_union (layers_disjoint ..),
    singles_mass G P A le_rfl,mul_add,doubles_sum_eq,add_sub_assoc]

theorem totalMass_nonneg (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :
    0 ≤ G.totalMass P A d :=
  sum_nonneg fun U _ => sum_nonneg fun D _ => (G.wt_pos P A U D).le

theorem First.total_pos (h : G.First A d) : 0 < G.totalMass P A d := by
  obtain ⟨U,hu,D,hd⟩ := h.witness
  have ha := ((mem_family A).mp hd).2.root
  apply sum_pos' (fun W _ => sum_nonneg (fun D _ => (G.wt_pos P A W D).le))
  exact ⟨U,mem_regions.mpr ⟨hu,ha⟩,G.mass_pos P A U ⟨D,hd⟩⟩

theorem First.margin_pos (h : G.First A d) : 0 < G.totalMargin P A d := by
  obtain ⟨U,hu,D,hd⟩ := h.witness
  have ha := ((mem_family A).mp hd).2.root
  apply sum_pos'
  · intro W _
    by_cases hw : (G.family A W).Nonempty
    · exact (mul_pos (G.margin_pos P A W hw) (G.mass_pos P A W hw)).le
    · simp [mass,not_nonempty_iff_eq_empty.mp hw]
  · have hh : (G.family A U).Nonempty := ⟨D,hd⟩
    exact ⟨U,mem_regions.mpr ⟨hu,ha⟩,mul_pos (G.margin_pos P A U hh) (G.mass_pos P A U hh)⟩

theorem First.gap (h : G.First A d) :
    2 * G.totalMargin P A d ≤ G.totalNext P A d := by
  rw [totalMargin,mul_sum]
  apply sum_le_sum
  intro U hu
  rw [← mul_assoc]
  exact G.aggregate P A U (h.min (mem_regions.mp hu).1)

end Cover
end
end NextMoment
