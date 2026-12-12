import NextMoment.Survivors

/-! Exact mixed derivative when a single label occurs twice including the root. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

theorem survivors_sum (G : Cover V E I) (A : Finset E) (w : E → ℝ) (hu : u ∈ U) :
    (∑ H ∈ G.residual A U u, ∏ k ∈ H, slotWeights nameOf w k) =
    ∑ D ∈ G.family A U, ((G.options D u).card : ℝ) * ∏ i ∈ D, w i := by
  have he (D : Finset E) :
      ((G.options D u).card : ℝ) * (∏ i ∈ D, w i) =
        ∑ _L ∈ G.options D u, ∏ i ∈ D, w i := by rw [sum_const,nsmul_eq_mul]
  simp_rw [he]
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => spelling z.1 z.2) ?_ ?_ ?_ ?_
  · intro z hz
    exact spelling_mem hu (mem_sigma.mp hz).1 (mem_sigma.mp hz).2
  · rintro ⟨D,L⟩ h ⟨D',L'⟩ h' e
    have hl := (mem_options.mp (mem_sigma.mp h).2).1.trans star_sub
    have hl' := (mem_options.mp (mem_sigma.mp h').2).1.trans star_sub
    obtain ⟨rfl,rfl⟩ := spelling_inj (show L ⊆ D from hl) (show L' ⊆ D' from hl') e
    rfl
  · intro H hh
    obtain ⟨D,hd,L,hl,he⟩ := residual_spelling hu hh
    exact ⟨⟨D,L⟩,mem_sigma.mpr ⟨hd,hl⟩,he⟩
  · intro z hz
    exact (spelling_weight w ((mem_options.mp (mem_sigma.mp hz).2).1.trans star_sub)).symm

def splitMass (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) (u : V) :=
  ∑ D ∈ G.family A U, G.wt P A U D * (G.options D u).card

theorem double_defect (G : Cover V E I) (P : Parameters E) (A : Finset E) (hu : u ∈ U) :
    (G.double u).defect (G.doubleSet A u) (G.vertex P A ∘ label u)
      (slotWeights nameOf P.tau) (twice U) =
    -(G.vertex P A u * G.splitMass P A U u) := by
  rw [defect,paired_sum hu,survivors_sum _ _ _ hu]
  have hn : none ∉ U.image some := by simp
  rw [twice,prod_insert hn,prod_image (show Function.Injective (some (α := V)) from fun _ _ h => Option.some.inj h).injOn,splitMass,mul_neg,
    mul_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro D _
  change (G.vertex P A u * ∏ v ∈ U, G.vertex P A v) * _ = _
  rw [wt]
  ring

theorem twice_card (U : Finset V) : (twice U).card = U.card + 1 := by
  rw [twice,card_insert_of_not_mem (by simp),card_image_of_injective _ (show Function.Injective (some (α := V)) from fun _ _ h => Option.some.inj h)]

theorem twice_insert (ha : G.a ∈ U) (u : V) :
    insert (G.double u).a (twice (U.erase G.a)) = twice U := by
  change insert (some G.a) _ = _
  rw [twice,twice,insert_comm,← image_insert,insert_erase ha]

variable [Fintype I] [Fintype V] [DecidableEq I]

theorem response_repeated (G : Cover V E I) (P : Parameters E) (A : Finset E)
    {d : ℕ} (ht : U.card ≤ d) (ha : G.a ∈ U) (hu : u ∈ U) :
    jet (label u) (G.response A P d) (twice (U.erase G.a)) =
      -(G.vertex P A u * G.splitMass P A U u) := by
  have hn : (G.double u).a ∉ twice (U.erase G.a) := by
    change some G.a ∉ _
    simp
  rw [(Model.double G A u).response P hn (by rw [twice_card,card_erase_add_one ha]; exact ht),
    twice_insert ha,G.double_defect P A hu]

end Cover
end
end NextMoment
