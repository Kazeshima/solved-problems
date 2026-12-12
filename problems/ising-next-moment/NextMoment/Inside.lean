import NextMoment.Average
import NextMoment.Response

/-! Edge subsets on a prescribed set of vertices. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

def inside (G : Cover V E I) (A : Finset E) (U : Finset V) :=
  A.filter (fun i => G.l i ∈ U ∧ G.r i ∈ U)

theorem mem_inside : e ∈ G.inside A U ↔ e ∈ A ∧ G.l e ∈ U ∧ G.r e ∈ U :=
  mem_filter

theorem inside_mono (h : U ⊆ W) : G.inside A U ⊆ G.inside A W :=
  fun _ he => mem_inside.mpr
    ⟨(mem_inside.mp he).1,h (mem_inside.mp he).2.1,h (mem_inside.mp he).2.2⟩

theorem inside_sub : G.inside A U ⊆ A := filter_subset ..

theorem inside_on : G.On U (G.inside A U) := fun _ h => (mem_inside.mp h).2

theorem sub_inside : D ⊆ G.inside A U ↔ D ⊆ A ∧ G.On U D :=
  ⟨fun h => ⟨h.trans inside_sub,inside_on.mono h⟩,
    fun h i hi => mem_inside.mpr ⟨h.1 hi,h.2 i hi⟩⟩

open scoped Classical in
def clusters (G : Cover V E I) (A : Finset E) (U : Finset V) :=
  (G.inside A U).powerset.filter (G.Conn U)

theorem mem_clusters : D ∈ G.clusters A U ↔ D ⊆ A ∧ G.On U D ∧ G.Conn U D := by
  classical
  simp [clusters,sub_inside,and_assoc]

theorem On.monoV (ho : G.On U D) (h : U ⊆ W) : G.On W D :=
  fun i hi => ⟨h (ho i hi).1,h (ho i hi).2⟩

theorem On.union (h : G.On U D) (k : G.On U L) : G.On U (D ∪ L) := by
  intro i hi
  exact (mem_union.mp hi).elim (h i) (k i)

theorem On.disjoint (h : G.On U D) (k : G.On W L) (hd : Disjoint U W) :
    Disjoint D L := disjoint_left.mpr fun i hi hj =>
      disjoint_left.mp hd (h i hi).1 (k i hj).1

theorem On.recover (h : G.On U D) (k : G.On W L) (hd : Disjoint U W) :
    G.inside (D ∪ L) U = D := by
  refine Subset.antisymm ?_ (sub_inside.mpr ⟨subset_union_left,h⟩)
  intro i hi
  rcases mem_inside.mp hi with ⟨hi,hl,_⟩
  exact (mem_union.mp hi).resolve_right (fun hk => disjoint_left.mp hd hl (k i hk).1)

def Reaches (G : Cover V E I) (K : Finset E) (v : V) :=
  ∀ p : V → Prop, (∀ i ∈ K, p (G.l i) ↔ p (G.r i)) → (p G.a ↔ p v)

theorem reaches_self : G.Reaches K G.a := fun _ _ => Iff.rfl

theorem reaches_step (hi : e ∈ K) : G.Reaches K (G.l e) ↔ G.Reaches K (G.r e) := by
  exact ⟨fun h p hp => (h p hp).trans (hp e hi),fun h p hp => (h p hp).trans (hp e hi).symm⟩

theorem reaches_iff (ha : G.a ∈ U) (hc : G.Conn U D)
    (h : G.On U D) (k : G.On W L) (hd : Disjoint U W) (v : V) :
    G.Reaches (D ∪ L) v ↔ v ∈ U := by
  refine ⟨fun hR => ?_,fun hv p hp => hc.mono subset_union_left p hp v hv⟩
  have he : ∀ i ∈ D ∪ L, G.l i ∈ U ↔ G.r i ∈ U := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact iff_of_true (h i hi).1 (h i hi).2
    · exact iff_of_false (disjoint_right.mp hd (k i hi).1) (disjoint_right.mp hd (k i hi).2)
  exact (hR (· ∈ U) he).mp ha

end Cover
end
end NextMoment
