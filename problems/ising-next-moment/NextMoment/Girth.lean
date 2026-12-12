import NextMoment.Sharp

/-! The factor two at the girth. This yields unconditional comparisons between consecutive gaps. -/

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

/-- Equivalently, every nonempty set on fewer than g vertices has fewer
internal edges than vertices. This definition counts parallel edges. -/
def GirthGE (G : Cover V E I) (g : ℕ) :=
  ∀ (U : Finset V), U.Nonempty → U.card < g → ∀ D, G.On U D → D.card < U.card

theorem GirthGE.sparse {g} (h : G.GirthGE g) : G.Sparse g :=
  fun U ha => h U ⟨_,ha⟩

theorem Simple.girth [Fintype E] (h : G.Simple) : G.GirthGE 3 := by
  rintro U ⟨v,hv⟩ hu D ho
  exact Simple.sparse (G := {G with a := v}) h U hv hu D ho

theorem girth_two (G : Cover V E I) : G.GirthGE 2 := by
  rintro U ⟨v,hv⟩ hu D ho
  have hh : D = ∅ := by
    by_contra hn
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have := one_lt_card.mpr
      (show ∃ x ∈ U, ∃ y ∈ U, x ≠ y from ⟨_,(ho i hi).1,_,(ho i hi).2,G.loopless i⟩)
    omega
  rw [hh,card_empty]
  exact card_pos.mpr ⟨v,hv⟩

theorem GirthGE.cyclic (h : G.GirthGE d) (hu : U.card = d) (ho : G.Failed U D)
    (hm : G.Minimum U) : G.Cyclic U D := by
  obtain ⟨L,hs,hl,hc⟩ := ho.skeleton
  refine ⟨L,hs,hl,hc,?_⟩
  have ht := adjusted_max hl hm hl.root hc
  by_contra hn
  have le : (G.star L G.a).card = 1 := by
    have hp := card_pos.mpr (hl.touched hl.root)
    simp only [adjusted,if_true] at ht hn
    omega
  obtain ⟨v,hv,vn⟩ := hl.large G.a
  have mem : (U.erase G.a).Nonempty := ⟨v,mem_erase.mpr ⟨vn,hv⟩⟩
  have on : G.On (U.erase G.a) (L \ G.star L G.a) := by
    intro i hi
    obtain ⟨he,hne⟩ := mem_sdiff.mp hi
    have hh := not_or.mp (show ¬ G.Touch G.a i from fun t => hne (mem_star.mpr ⟨he,t⟩))
    exact ⟨mem_erase.mpr ⟨hh.1,(hl.edges i he).1⟩,mem_erase.mpr ⟨hh.2,(hl.edges i he).2⟩⟩
  have hh := h _ mem ((card_erase_lt_of_mem hl.root).trans_eq hu) _ on
  obtain ⟨i,hi⟩ := card_eq_one.mp le
  have hiL : i ∈ L := star_sub (G := G) (u := G.a) (by rw [hi]; simp)
  have he : L \ G.star L G.a = L.erase i := by
    ext j
    rw [hi,mem_sdiff,mem_erase,mem_singleton,and_comm]
  rw [he] at hh
  have := card_erase_add_one hiL
  have := card_erase_add_one hl.root
  omega

theorem GirthGE.all (h : G.GirthGE d) (ho : G.First A d) :
    G.cycleMass P A d = G.totalMass P A d := by
  apply sum_congr rfl
  intro U hu
  have eq : G.group A U true = G.family A U := by
    ext D
    rw [mem_group,mem_family]
    have hc := (mem_regions.mp hu).1
    exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,h.cyclic hc z.2 (ho.min hc)⟩⟩
  rw [groupMass,mass,eq]

variable [Fintype E]

theorem GirthGE.gap {g : ℕ} (h : G.GirthGE g) :
    2 * G.q P univ 1 * (G.q P univ g - G.base.q P univ g) ≤
      G.q P univ (g+1) - G.base.q P univ (g+1) := by
  rcases G.dichotomy P with he|⟨d,hf,_⟩
  · simp [he]
  rcases (hf.of_sparse h.sparse).eq_or_lt with rfl|hlt
  · exact (hf.twice P (h.all P hf)).le
  rw [hf.equal P g hlt,sub_self,mul_zero]
  exact sub_nonneg.mpr (hf.through P (by omega))

theorem second_to_third (G : Cover V E I) (P : Parameters E) :
    2 * G.q P univ 1 * (G.q P univ 2 - G.base.q P univ 2) ≤
      G.q P univ 3 - G.base.q P univ 3 := G.girth_two.gap P

theorem Simple.third_to_fourth (h : G.Simple) :
    2 * G.q P univ 1 * (G.q P univ 3 - G.base.q P univ 3) ≤
      G.q P univ 4 - G.base.q P univ 4 := h.girth.gap P

end Cover
end
end NextMoment
