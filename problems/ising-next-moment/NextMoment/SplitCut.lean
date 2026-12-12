import NextMoment.Contract

/-! A disconnected split after removing the hard bond is exactly a cut of the incidence set. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

theorem redirect_iff {p : Option V → Prop} (ht : G.Touch u i)
    (hne : ¬ (p (some u) ↔ p none)) :
    (p (redirect u (G.l i)) ↔ p (redirect u (G.r i))) ↔
      ¬ (p (some (G.l i)) ↔ p (some (G.r i))) := by
  rcases ht with e|e
  · simp [redirect,e,(G.loopless i).symm.trans_eq e]
    tauto
  · simp [redirect,e,(G.loopless i).trans_eq e]
    tauto

theorem not_conn_cut (h : G.Conn U (D ∪ L)) (hu : u ∈ U) (hs : L ⊆ G.star A u)
    (hd : Disjoint D L) (hn : ¬ (G.double u).Conn (twice U) (ordinarySet D L)) :
    ∃ p, G.Cut (D ∪ L) L p := by
  unfold Conn at hn
  push_neg at hn
  obtain ⟨q,hq,v,hv,hne⟩ := hn
  have hex : ∃ p : Option V → Prop, (G.double u).Solid (ordinarySet D L) p ∧
      ¬ p (some G.a) ∧ p v := by
    rcases hne with ⟨h,hh⟩|⟨h,hh⟩
    · exact ⟨fun x => ¬ q x,fun i hi => not_congr (hq i hi),not_not.mpr h,hh⟩
    · exact ⟨q,hq,h,hh⟩
  obtain ⟨p,hp,ha,hv'⟩ := hex
  have diff : ¬ (p (some u) ↔ p none) :=
    fun e => ha ((contract_conn h (Subset.refl _) hp hu e v hv).mpr hv')
  refine ⟨p ∘ some,ha,fun i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact iff_of_true (hp _ (primary_mem.mpr hi)) (disjoint_left.mp hd hi)
  · exact iff_of_false ((redirect_iff (mem_star.mp (hs hi)).2 diff).mp
      (hp _ (extra_mem.mpr hi))) (not_not.mpr hi)

theorem cut_not_conn (hu : u ∈ U) (hs : L ⊆ G.star A u)
    (hd : Disjoint D L) {p : V → Prop} (hc : G.Cut (D ∪ L) L p) :
    ¬ (G.double u).Conn (twice U) (ordinarySet D L) := by
  let q (v : Option V) := v.elim (¬ p u) p
  have hn : ¬ (q (some u) ↔ q none) := by
    change ¬ (p u ↔ ¬ p u)
    tauto
  have hh : (G.double u).Solid (ordinarySet D L) q := by
    intro k hk
    rcases ordinary_cases hk with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact (hc.edges _ (mem_union_left _ hi)).mpr (disjoint_left.mp hd hi)
    · apply (redirect_iff (mem_star.mp (hs hi)).2 hn).mpr
      exact fun he => (hc.edges _ (mem_union_right _ hi)).mp he hi
  intro h
  exact hn ((h q hh _ (some_twice.mpr hu)).symm.trans (h q hh none none_twice))

end Cover
end
end NextMoment
