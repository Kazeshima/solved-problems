import NextMoment.Slots

/-! One extra occurrence at u. The root occurrence is always the original one. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

def label (u : V) (v : Option V) := v.getD u

def redirect (u v : V) : Option V := if v = u then none else some v

@[simp] theorem label_redirect (u v : V) : label u (redirect u v) = v := by
  by_cases h : v = u <;> simp [label,redirect,h]

def primary (e : E) := some (e,false)
def extra (e : E) := some (e,true)
def nameOf (x : Option (E × Bool)) := x.map Prod.fst

theorem primary_inj : Function.Injective (primary (E := E)) := by
  intro i j h
  exact (Prod.mk.inj (Option.some.inj h)).1

theorem extra_inj : Function.Injective (extra (E := E)) := by
  intro i j h
  exact (Prod.mk.inj (Option.some.inj h)).1

def double (G : Cover V E I) (u : V) : Cover (Option V) (Option (E × Bool)) I where
  l
    | none => some u
    | some (e,false) => some (G.l e)
    | some (e,true) => redirect u (G.l e)
  r
    | none => none
    | some (e,false) => some (G.r e)
    | some (e,true) => redirect u (G.r e)
  loopless := by
    rintro (_|⟨e,_|_⟩)
    · simp
    · exact fun h => G.loopless e (Option.some.inj h)
    · intro h
      exact G.loopless e (by simpa using congrArg (label u) h)
  lift x := (nameOf x).elim (Equiv.refl _) G.lift
  a := some G.a
  x := G.x

def ordinarySet (D L : Finset E) := D.image primary ∪ L.image extra
def doubleSet (G : Cover V E I) (A : Finset E) (u : V) :=
  insert none (ordinarySet A (G.star A u))

@[simp] theorem primary_mem : primary e ∈ ordinarySet D L ↔ e ∈ D := by
  simp [ordinarySet,primary,extra]

@[simp] theorem extra_mem : extra e ∈ ordinarySet D L ↔ e ∈ L := by
  simp [ordinarySet,primary,extra]

@[simp] theorem none_out : none ∉ ordinarySet D L := by simp [ordinarySet,primary,extra]

@[simp] theorem primary_double : primary e ∈ G.doubleSet A u ↔ e ∈ A := by
  simp [doubleSet,show primary e ≠ none from by simp [primary]]

@[simp] theorem extra_double : extra e ∈ G.doubleSet A u ↔ e ∈ G.star A u := by
  simp [doubleSet,show extra e ≠ none from by simp [extra]]

theorem ordinary_cases {k : Option (E × Bool)} (hk : k ∈ ordinarySet D L) :
    (∃ i ∈ D, k = primary i) ∨ ∃ i ∈ L, k = extra i := by
  rcases mem_union.mp hk with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact .inl ⟨i,hi,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact .inr ⟨i,hi,rfl⟩

theorem ordinary_inside : ordinarySet D L ⊆ G.doubleSet A u ↔ D ⊆ A ∧ L ⊆ G.star A u := by
  constructor
  · exact fun h => ⟨fun _ hi => primary_double.mp (h (primary_mem.mpr hi)),
      fun _ hi => extra_double.mp (h (extra_mem.mpr hi))⟩
  · intro h k hk
    rcases ordinary_cases hk with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact primary_double.mpr (h.1 hi)
    · exact extra_double.mpr (h.2 hi)

end Cover
end
end NextMoment
