import NextMoment.Girth

/-! Every split survives when the connected obstruction has one independent cycle. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

theorem all_choices (h : G.Failed U D) (hc : D.card = U.card) (hu : u ∈ U) :
    G.options D u = (G.star D u).powerset := by
  ext S
  rw [mem_options,mem_powerset]
  refine ⟨And.left,fun hs => ⟨hs,?_⟩⟩
  have he := sdiff_union_of_subset (hs.trans star_sub)
  have hh : G.Failed U ((D \ S) ∪ S) := by rwa [he]
  have ok := survives_iff hh hu hs disjoint_sdiff.symm
  rw [he] at ok
  apply ok.mpr
  intro hn
  obtain ⟨L,hl,_,size⟩ := hn.skeleton
  have hb : (ordinarySet (D \ S) S).card ≤ D.card := by
    unfold ordinarySet
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (card_sdiff_add_card_eq_card (hs.trans star_sub)).le)
  have hh' := (card_le_card hl).trans hb
  rw [size,twice_card,hc] at hh'
  omega

theorem option_power (h : G.Failed U D) (hc : D.card = U.card) (hu : u ∈ U) :
    (G.factor u : ℝ) * (G.options D u).card = 2 ^ G.adjusted D u := by
  rw [all_choices h hc hu,card_powerset,adjusted,factor]
  split <;> simp [pow_succ,mul_comm]

theorem power_sum (h : G.Failed U D) (hm : G.Minimum U) (hc : D.card = U.card) :
    (∑ v ∈ U, (2:ℝ) ^ G.adjusted D v) = 4 * (U.card + 1 : ℝ) := by
  have eq (v) (hv : v ∈ U) :
      (2:ℝ)^G.adjusted D v = 4 * (G.adjusted D v : ℝ) - 4 := by
    have := adjusted_min h hm hv
    have := adjusted_max h hm hv hc
    have he : G.adjusted D v = 2 ∨ G.adjusted D v = 3 := by omega
    rcases he with he|he <;> rw [he] <;> norm_num
  have hs : ∑ v ∈ U, (G.adjusted D v : ℝ) = 2*(U.card : ℝ)+1 := by
    exact_mod_cast (adjusted_sum h).trans (by rw [hc])
  rw [sum_congr rfl eq,sum_sub_distrib,← mul_sum,hs,sum_const,nsmul_eq_mul]
  ring

theorem unicyclic (h : G.Failed U D) (hm : G.Minimum U) (hc : D.card = U.card)
    (b : V → ℝ) :
    4 * (U.card + 1 : ℝ) - G.cost b U D =
      ∑ v ∈ U, (1-b v) * 2 ^ G.adjusted D v := by
  rw [← power_sum h hm hc,cost,← sum_sub_distrib]
  apply sum_congr rfl
  intro v hv
  rw [option_power h hc hv]
  ring

end Cover
end
end NextMoment
