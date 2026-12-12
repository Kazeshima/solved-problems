import NextMoment.Projection

/-! A model for arbitrary repeated labels. Opposite hard bonds have the same exclusion effect as a single one. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {Y B : Type*} [DecidableEq Y] [DecidableEq B] {F : Cover Y B I}
  {l : Y → V} {o : B → Option E} {J H : Finset B} {y z : Y} {k : B} {R₀ : Finset Y}

abbrev Bonds (Y E : Type*) := {p : Y × Y // p.1 ≠ p.2} × Option E

def slots (G : Cover V E I) (y : Y) : Cover Y (Bonds Y E) I where
  l k := k.1.1.1
  r k := k.1.1.2
  loopless k := k.1.2
  lift k := k.2.elim (Equiv.refl _) G.lift
  a := y
  x := G.x

variable [Fintype Y]

open scoped Classical in
def listed (G : Cover V E I) (A : Finset E) (l : Y → V) :=
  (univ ×ˢ insert none (A.image some) : Finset (Bonds Y E)).filter fun k =>
    k.2.elim (l k.1.1.1 = l k.1.1.2) (fun e => l k.1.1.1 = G.l e ∧ l k.1.1.2 = G.r e)

theorem mem_listed_some {p : {p : Y × Y // p.1 ≠ p.2}} :
    (p,some e) ∈ G.listed A l ↔ e ∈ A ∧ l p.1.1 = G.l e ∧ l p.1.2 = G.r e := by
  simp [listed]

theorem mem_listed_none {p : {p : Y × Y // p.1 ≠ p.2}} :
    (p,none) ∈ G.listed A l ↔ l p.1.1 = l p.1.2 := by
  simp [listed]

theorem model_slots (A : Finset E) (hy : l y = G.a) :
    G.Model A (G.slots y) (G.listed A l) l Prod.snd := by
  refine ⟨hy,rfl,?_,?_,?_,?_⟩
  · rintro ⟨p,k⟩ hk e (ho : k = some e)
    subst k
    obtain ⟨he,h₁,h₂⟩ := mem_listed_some.mp hk
    exact ⟨he,h₁,h₂,rfl⟩
  · rintro ⟨p,k⟩ hk (ho : k = none)
    subst k
    exact ⟨mem_listed_none.mp hk,rfl⟩
  · intro j k e he h₁ h₂
    have ne : j ≠ k := fun h => G.loopless e (h₁.symm.trans ((congrArg l h).trans h₂))
    refine ⟨(⟨(j,k),ne⟩,some e),⟨mem_listed_some.mpr ⟨he,h₁,h₂⟩,rfl,rfl,rfl⟩,?_⟩
    exact fun i hi => Prod.ext (Subtype.ext (Prod.ext hi.2.1 hi.2.2.1)) hi.2.2.2
  · intro j k ne eq
    exact ⟨(⟨(j,k),ne⟩,none),mem_listed_none.mpr eq,rfl,Or.inl ⟨rfl,rfl⟩⟩

variable [Fintype I] [Fintype V] [DecidableEq I]

theorem response_small (P : Parameters E) (A : Finset E) (hy : l y = G.a)
    {d : ℕ} (ha : y ∉ R₀) (ht : R₀.card ≤ d)
    (hn : ∀ D, ¬ G.Failed (insert G.a (R₀.image l)) D) :
    jet l (G.response A P d) R₀ = 0 :=
  (model_slots A hy).jet_zero P ha ht hn

theorem response_distinct (P : Parameters E) (A : Finset E)
    {d : ℕ} (ha : G.a ∉ T) (ht : T.card ≤ d) :
    jet id (G.response A P d) T = G.mass P A (insert G.a T) := by
  rw [(Model.id G A).response P ha ht,← defect_mass]
  rfl

end Cover
end
end NextMoment
