import WernerHolevo.Schedule

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Nineteen

abbrev I := Fin 4
abbrev P := Points I
abbrev Z := Option P

def u (i : I) := some (i,false)
def v (i : I) := some (i,true)

def p₀ : Fin 7 → Z := ![u 3,none,u 1,u 2,v 3,v 1,v 2]
def p₁ : Fin 7 → Z := ![v 3,none,v 2,v 0,u 3,u 2,u 0]
def p₂ : Fin 3 → Z := ![v 0,u 1,v 3]
def q₂ : Fin 4 → Z := ![u 0,none,v 1,u 3]
def p₃ : Fin 3 → Z := ![v 2,u 0,u 1]
def q₃ : Fin 4 → Z := ![u 2,none,v 0,v 1]

def row₀ : Route Z := ⟨fun b => some (0,b),7,by decide,p₀,Outside.empty _⟩
def row₁ : Route Z := ⟨fun b => some (1,b),7,by decide,p₁,Outside.empty _⟩
def row₂ : Route Z := ⟨fun b => some (2,b),3,by decide,p₂,Outside.ring q₂ (by decide) rfl⟩
def row₃ : Route Z := ⟨fun b => some (3,b),3,by decide,p₃,Outside.ring q₃ (by decide) rfl⟩

def row : I → Route Z := ![row₀,row₁,row₂,row₃]

def pairing (a : P) : P :=
  let f : I → P := ![(0,false),(3,false),(3,true),(2,false)]
  let g : I → P := ![(1,true),(1,false),(2,true),(0,true)]
  if a.2 then g a.1 else f a.1

def perm : P ≃ P :=
  Equiv.ofBijective pairing ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨by unfold Function.Surjective; decide +kernel,rfl⟩)

set_option synthInstance.maxSize 4096

theorem full : ∀ i, (row i).Full := by
  intro i
  fin_cases i
  · constructor
    · change 2+7+Fintype.card Empty = _
      simp [Z,P,Points,I]
    have h : ∀ x : Z, (∃ b, some (0,b) = x) ∨ ∃ j, p₀ j = x := by decide +kernel
    exact fun x => (h x).imp_right Or.inl
  · constructor
    · change 2+7+Fintype.card Empty = _
      simp [Z,P,Points,I]
    have h : ∀ x : Z, (∃ b, some (1,b) = x) ∨ ∃ j, p₁ j = x := by decide +kernel
    exact fun x => (h x).imp_right Or.inl
  · constructor
    · change 2+3+Fintype.card (Fin 4) = _
      simp [Z,P,Points,I]
    change ∀ x : Z, (∃ b, some (2,b) = x) ∨ (∃ j, p₂ j = x) ∨ ∃ j, q₂ j = x
    decide +kernel
  constructor
  · change 2+3+Fintype.card (Fin 4) = _
    simp [Z,P,Points,I]
  change ∀ x : Z, (∃ b, some (3,b) = x) ∨ (∃ j, p₃ j = x) ∨ ∃ j, q₃ j = x
  decide +kernel

def anywhere (x y : Z) :=
  Near p₀ x y ∨ Near p₁ x y ∨ Near p₂ x y ∨ Near q₂ x y ∨ Near p₃ x y ∨ Near q₃ x y

theorem route_link {x y : Z} (h : anywhere x y) : ∃ i, (row i).link x y := by
  rcases h with h|h|h|h|h|h
  · exact ⟨0,Or.inl (Or.inl h)⟩
  · exact ⟨1,Or.inl (Or.inl h)⟩
  · exact ⟨2,Or.inl (Or.inl h)⟩
  · exact ⟨2,Or.inl (Or.inr h)⟩
  · exact ⟨3,Or.inl (Or.inl h)⟩
  exact ⟨3,Or.inl (Or.inr h)⟩

local instance (x y : Z) : Decidable (anywhere x y) := by
  unfold anywhere Near Adjacent
  infer_instance

local instance (x y : P) : Decidable (Matched perm x y) := by
  unfold Matched
  infer_instance

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem schedule : SchedulePlus row perm where
  full := full
  hole := by intro i; fin_cases i <;> intro b <;> rfl
  pole := by
    have h : ∀ x : P, anywhere none (some x) := by decide +kernel
    exact fun x => route_link (h x)
  all := by
    have h : ∀ x y : P, x.1 ≠ y.1 →
        Matched perm x y ∨ anywhere (some x) (some y) := by decide +kernel
    exact fun x y hxy => (h x y hxy).imp_right route_link

theorem solution : Optimal (EndRound.V I) := schedule.solve (by simp [I])

end Nineteen

end WernerHolevo
