import NextMoment.Refined
import Mathlib.Tactic.LinearCombination

/-! The common first moment and the strict comparison normalized by this moment. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

theorem q_one (G : Cover V E I) (P : Parameters E) (A : Finset E) :
    G.q P A 1 = (1 - G.vertex P A G.a) / 2 := by
  let Z := down (G.gas A P.tau) G.a G.x (G.vertex P A)
  have he : constantCoeff ℝ Z = G.vertex P A G.a := by
    have ht := congrArg (constantCoeff ℝ)
      (down_mul (G.gas A P.tau) G.a G.x (G.vertex P A))
    rw [map_mul,partition_unit,pinned,constant_uniform,Gas.N,map_mul,Gas.Z,Gas.constant_part,
       mul_one,MvPolynomial.constantCoeff_C,mul_one] at ht
    exact ht
  have ha : linear 1 1 = 2 := by
    rw [linear,mul_one,coeff_plus _ _ (by decide)]
    norm_num
  have hb : linear 1 (X * Z) = G.vertex P A G.a := by
    rw [linear,mul_left_comm,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,map_mul,map_pow,
        constant_plus,one_pow,one_mul,he]
  change HighField.moment (1 - C ℝ 2 * (X * Z)) 1 = _
  rw [HighField.moment,linear_sub,ha,linear_mul,hb,pow_one]
  ring


def cycleMass (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :=
  ∑ U ∈ regions G.a d, G.groupMass P A U true

theorem cycleMass_nonneg (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :
    0 ≤ G.cycleMass P A d :=
  sum_nonneg fun U _ => sum_nonneg fun D _ => (G.wt_pos P A U D).le

theorem First.next_strict (h : G.First A d) :
    4 * (1 - G.vertex P A G.a) * (G.totalMass P A d + G.cycleMass P A d) <
      G.totalNext P A d := by
  rw [totalMass,cycleMass,totalNext,← sum_add_distrib,mul_sum]
  apply sum_lt_sum
  · intro U hu
    by_cases hn : (G.family A U).Nonempty
    · exact (G.refined P A U (h.min (mem_regions.mp hu).1) hn).le
    · simp [mass,nextTerm,groupMass,group,not_nonempty_iff_eq_empty.mp hn]
  · obtain ⟨U,hu,D,hd⟩ := h.witness
    exact ⟨U,mem_regions.mpr ⟨hu,((mem_family A).mp hd).2.root⟩,G.refined P A U (h.min hu) ⟨D,hd⟩⟩

theorem First.mixed (h : G.First A d) :
    G.q P A 1 * (G.q P A d - G.base.q P A d + 2 * G.cycleMass P A d / 4^d) +
      2 * G.totalMass P A (d+1) / 4^(d+1) <
      G.q P A (d+1) - G.base.q P A (d+1) := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (4:ℝ)^(d+1))
  rw [h.next_exact P,mul_add,mul_div_cancel₀ _ (by positivity : (4:ℝ)^(d+1) ≠ 0)]
  have he : (4:ℝ)^(d+1) *
      (G.q P A 1 * (G.q P A d - G.base.q P A d + 2 * G.cycleMass P A d / 4^d)) =
      4 * (1 - G.vertex P A G.a) * (G.totalMass P A d + G.cycleMass P A d) := by
    rw [pow_succ,q_one]
    have hn := mul_div_cancel₀ (2 * G.cycleMass P A d) (by positivity : (4:ℝ)^d ≠ 0)
    linear_combination 2 * (1 - G.vertex P A G.a) * (h.leading_exact P + hn)
  rw [he,add_comm]
  exact add_lt_add_left (h.next_strict P) _

theorem First.sharp (h : G.First A d) :
    G.q P A 1 * (G.q P A d - G.base.q P A d) <
      G.q P A (d+1) - G.base.q P A (d+1) := by
  have hn : 0 ≤ G.q P A 1 := by
    rw [q_one]
    exact div_nonneg (sub_nonneg.mpr (G.vertex_le P A _)) (by norm_num)
  apply lt_of_le_of_lt _ (h.mixed P)
  have := G.cycleMass_nonneg P A d
  have := G.totalMass_nonneg P A (d+1)
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hn)
    (le_add_of_nonneg_right (by positivity))

theorem First.twice (h : G.First A d) (hall : G.cycleMass P A d = G.totalMass P A d) :
    2 * G.q P A 1 * (G.q P A d - G.base.q P A d) <
      G.q P A (d+1) - G.base.q P A (d+1) := by
  have hm := h.mixed P
  have he : 2 * G.cycleMass P A d / 4^d = G.q P A d - G.base.q P A d := by
    rw [hall,← h.leading_exact P,mul_div_cancel_left₀ _ (by positivity)]
  rw [he,← two_mul,← mul_assoc,mul_comm (G.q P A 1)] at hm
  have := G.totalMass_nonneg P A (d+1)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hm


end Cover
end
end NextMoment
