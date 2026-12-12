import NextMoment.Strict

/-! A lower bound for the ratio of the two differences using only the bonds at the root. -/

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

theorem local_drift (G : Cover V E I) (P : Parameters E) (A : Finset E)
    (hu : (G.family A U).Nonempty) :
    0 < P.drift (G.star A G.a) ∧ P.drift (G.star A G.a) < G.margin P A U := by
  obtain ⟨D,hd⟩ := hu
  obtain ⟨hs,h⟩ := (mem_family A).mp hd
  have hh (v) (hv : v ∈ U) := P.drift_pos ((h.touched hv).mono (star_mono hs))
  obtain ⟨v,hv,hn⟩ := h.large G.a
  have hp := sum_pos (s := U.erase G.a) (f := fun i => P.drift (G.star A i))
    (fun i hi => hh i (mem_erase.mp hi).2) ⟨v,mem_erase.mpr ⟨hn,hv⟩⟩
  refine ⟨hh G.a h.root,?_⟩
  rw [margin,← sum_erase_add _ _ h.root]
  exact lt_add_of_pos_left _ hp

theorem First.root_margin (h : G.First A d) :
    0 < P.drift (G.star A G.a) ∧
    P.drift (G.star A G.a) * G.totalMass P A d < G.totalMargin P A d := by
  obtain ⟨U,hu,D,hd⟩ := h.witness
  have he : (G.family A U).Nonempty := ⟨D,hd⟩
  have ht := G.local_drift P A he
  refine ⟨ht.1,?_⟩
  rw [totalMass,totalMargin,mul_sum]
  apply sum_lt_sum
  · intro W _
    by_cases hw : (G.family A W).Nonempty
    · exact mul_le_mul_of_nonneg_right (G.local_drift P A hw).2.le (G.mass_pos P A W hw).le
    · simp [mass,not_nonempty_iff_eq_empty.mp hw]
  · exact ⟨U,mem_regions.mpr ⟨hu,((mem_family A).mp hd).2.root⟩,
      mul_lt_mul_of_pos_right ht.2 (G.mass_pos P A U he)⟩

theorem First.ratio_bound (h : G.First A d) :
    P.drift (G.star A G.a) * (G.q P A d - G.base.q P A d) <
      4 * (G.q P A (d+1) - G.base.q P A (d+1)) := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (4:ℝ)^d)
  rw [mul_left_comm,h.leading_exact P,← mul_assoc ((4:ℝ)^d),← pow_succ]
  apply lt_of_lt_of_le _ (h.lower_bound P)
  linarith only [(h.root_margin P).2,G.totalMass_nonneg P A (d+1)]

variable [Fintype E]

theorem through_three (G : Cover V E I) (P : Parameters E) (k : ℕ) (hk : k ≤ 3) :
    G.base.q P univ k ≤ G.q P univ k := by
  rcases G.dichotomy P with he|⟨d,h,hd,_⟩
  · rw [he]
  · exact h.through P (by omega)

end Cover
end
end NextMoment
