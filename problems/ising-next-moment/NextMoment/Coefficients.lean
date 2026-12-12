import NextMoment.Keys

/-! Coefficients of the response difference through one order beyond first detection. -/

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

theorem response_vanish (P : Parameters E) (A : Finset E)
    (ht : m.degree ≤ d) (hn : ∀ D, ¬ G.Failed (footprint G.a m) D) :
    coeff m (G.response A P d) = 0 := by
  obtain ⟨l,T,h₁,h₂,h₃⟩ := slots_of_index m G.a
  have hc : T.card ≤ d := by rw [← index_degree l,h₃]; exact ht
  have hs : T.image l = m.support := by rw [← index_support,h₃]
  have h := response_small P A h₁ h₂ hc (by rw [hs]; exact hn)
  rw [jet,h₃] at h
  exact (mul_eq_zero.mp h).resolve_left (multi_pos _).ne'

theorem response_key (P : Parameters E) (A : Finset E)
    (ht : U.card ≤ d+1) (ha : G.a ∈ U) :
    coeff (key G.a U) (G.response A P d) = G.mass P A U := by
  have hd := card_erase_add_one ha
  have h := response_distinct P A (not_mem_erase G.a U : G.a ∉ U.erase G.a)
    (by omega : (U.erase G.a).card ≤ d)
  rw [jet,plain_multi,one_mul,insert_erase ha] at h
  exact h

theorem repeated_index (a : V) :
    index (label u) (twice (U.erase a)) = repeated a U u := by
  rw [index,twice,sum_insert (by simp),sum_image
    (show Function.Injective (some (α := V)) from fun _ _ h => Option.some.inj h).injOn,add_comm]
  rfl

theorem response_repeat (P : Parameters E) (A : Finset E)
    (ht : U.card ≤ d) (ha : G.a ∈ U) (hu : u ∈ U) :
    2 * coeff (repeated G.a U u) (G.response A P d) =
      -(G.vertex P A u * ((G.factor u : ℝ) * G.splitMass P A U u)) := by
  have h := G.response_repeated P A ht ha hu
  rw [jet,repeated_index] at h
  have hm : multi (repeated G.a U u) * G.factor u = 2 := by
    rw [repeated,multi_add,key,plain_multi,plain_value,factor]
    by_cases he : u = G.a
    · simp [he]
    · norm_num [he,hu]
  rw [← hm,mul_right_comm _ (G.factor u : ℝ),h]
  ring

theorem weighted_split (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) :
    (∑ v ∈ U, G.vertex P A v * ((G.factor v : ℝ) * G.splitMass P A U v)) =
    4 * (U.card + 1 : ℝ) * G.mass P A U - G.nextTerm P A U := by
  unfold mass nextTerm splitMass cost
  simp_rw [mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro D _
  rw [mul_sub,mul_comm _ (4 * _),sub_sub_cancel,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

end Cover
end
end NextMoment
