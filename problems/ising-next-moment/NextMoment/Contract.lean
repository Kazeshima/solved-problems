import NextMoment.DoubleModel

/-! Contracting the repeated occurrence at a hard bond, or at a doubly selected bond. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

def twice (U : Finset V) := insert none (U.image some)

@[simp] theorem some_twice : some u ∈ twice U ↔ u ∈ U := by simp [twice]

@[simp] theorem none_twice : none ∈ twice U := mem_insert_self ..

theorem redirect_mem (hu : u ∈ U) (v : V) :
    redirect u v ∈ twice U ↔ v ∈ U := by
  by_cases e : v = u <;> simp [redirect,e,hu]

theorem twice_image (hu : u ∈ U) : (twice U).image (label u) = U := by
  rw [twice,image_insert,image_image]
  change insert u (U.image id) = U
  rw [image_id,insert_eq_of_mem hu]

theorem double_on (hu : u ∈ U) (ho : G.On U (D ∪ L)) :
    (G.double u).On (twice U) (insert none (ordinarySet D L)) := by
  intro k hk
  rcases mem_insert.mp hk with rfl|hs
  · exact ⟨some_twice.mpr hu,none_twice⟩
  rcases ordinary_cases hs with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · obtain ⟨hl,hr⟩ := ho e (mem_union_left _ he)
    exact ⟨some_twice.mpr hl,some_twice.mpr hr⟩
  · obtain ⟨hl,hr⟩ := ho e (mem_union_right _ he)
    exact ⟨(redirect_mem hu _).mpr hl,(redirect_mem hu _).mpr hr⟩

def Solid (G : Cover V E I) (D : Finset E) (p : V → Prop) :=
  ∀ i ∈ D, p (G.l i) ↔ p (G.r i)

theorem contract_conn (h : G.Conn U (D ∪ L)) (hs : ordinarySet D L ⊆ H)
    {p : Option V → Prop} (hp : (G.double u).Solid H p) (hu : u ∈ U)
    (he : p (some u) ↔ p none) :
    ∀ v ∈ twice U, p (some G.a) ↔ p v := by
  have hh (v : V) : p (redirect u v) ↔ p (some v) := by
    by_cases hn : v = u
    · simpa [redirect,hn] using he.symm
    · simp [redirect,hn]
  have hi : ∀ i ∈ D ∪ L, p (some (G.l i)) ↔ p (some (G.r i)) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hp _ (hs (primary_mem.mpr hi))
    · exact (hh _).symm.trans ((hp (extra i) (hs (extra_mem.mpr hi))).trans (hh _))
  intro v hv
  rcases v with _|v
  · exact (h (p ∘ some) hi _ hu).trans he
  · exact h (p ∘ some) hi _ (some_twice.mp hv)

theorem contract_clash (h : G.Failed U (D ∪ L)) (hs : ordinarySet D L ⊆ H)
    {f : Option V → I} (hf : (G.double u).Section H f) (he : f (some u) = f none) : False := by
  have hh (v : V) : f (redirect u v) = f (some v) := by
    by_cases hn : v = u
    · simpa [redirect,hn] using he.symm
    · simp [redirect,hn]
  apply h.clash (f ∘ some)
  refine ⟨hf.1,fun i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact hf.2 _ (hs (primary_mem.mpr hi))
  · have eq : f (redirect u (G.r i)) = G.lift i (f (redirect u (G.l i))) :=
      hf.2 (extra i) (hs (extra_mem.mpr hi))
    rw [hh,hh] at eq
    exact eq

theorem hard_failed (h : G.Failed U (D ∪ L)) (hu : u ∈ U) :
    (G.double u).Failed (twice U) (insert none (ordinarySet D L)) := by
  refine ⟨some_twice.mpr h.root,double_on hu h.edges,?_,?_⟩
  · exact fun p hp => contract_conn h.conn (subset_insert ..) hp hu (hp none (mem_insert_self ..))
  · exact fun f hf => contract_clash h (subset_insert ..) hf (hf.2 none (mem_insert_self ..)).symm

theorem both_failed (h : G.Failed U (D ∪ L)) (hu : u ∈ U) (hi : i ∈ D) (hj : i ∈ L)
    (ht : G.Touch u i) :
    (G.double u).Failed (twice U) (ordinarySet D L) := by
  refine ⟨some_twice.mpr h.root,(double_on hu h.edges).mono (subset_insert ..),?_,?_⟩
  · intro p hp
    apply contract_conn h.conn (Subset.refl _) hp hu
    have old : p (some (G.l i)) ↔ p (some (G.r i)) := hp _ (primary_mem.mpr hi)
    have new : p (redirect u (G.l i)) ↔ p (redirect u (G.r i)) := hp _ (extra_mem.mpr hj)
    rcases ht with e|e
    · simp [redirect,e,(G.loopless i).symm.trans_eq e] at old new
      exact old.trans new.symm
    · simp [redirect,e,(G.loopless i).trans_eq e] at old new
      exact old.symm.trans new
  · intro f hf
    apply contract_clash h (Subset.refl _) hf
    have old : f (some (G.r i)) = G.lift i (f (some (G.l i))) := hf.2 _ (primary_mem.mpr hi)
    have new : f (redirect u (G.r i)) = G.lift i (f (redirect u (G.l i))) :=
      hf.2 _ (extra_mem.mpr hj)
    rcases ht with e|e
    · simp [redirect,e,(G.loopless i).symm.trans_eq e] at old new
      exact (G.lift i).injective (old.symm.trans new)
    · simp [redirect,e,(G.loopless i).trans_eq e] at old new
      exact old.trans new.symm

end Cover
end
end NextMoment
