import SparseWH.Partner
import SparseWH.Gather
import SparseWH.Kit

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! A matching formulation of the commutative quasigroups with holes
    used in the almost-resolvable construction of Dejter et al. -/

variable {X G : Type}

structure Frame (f : X → G) where
  mate : X → X → X
  inv : ∀ q, Function.Involutive (mate q)
  fixed : ∀ q x, mate q x=x ↔ f x=f q
  meet : ∀ x y, f x ≠ f y → ∃ q, mate q x=y

namespace Frame

abbrev Cells (X : Type) := X × Bool × Bool
abbrev Group (f : X → G) (g : G) := {x : X // f x=g}
abbrev Rest (f : X → G) (g : G) := {x : X // f x≠g}

variable {f : X → G}

def order (f : X → G) (g : G) : Option (Cells X) ≃
    Option (Cells (Group f g)) ⊕ Cells (Rest f g) where
  toFun
    | none => .inl none
    | some (x,b) => if h : f x=g then .inl (some (⟨x,h⟩,b)) else .inr (⟨x,h⟩,b)
  invFun
    | .inl none => none
    | .inl (some (x,b)) => some (x.val,b)
    | .inr (x,b) => some (x.val,b)
  left_inv := by
    rintro (_|⟨x,b⟩)
    · rfl
    by_cases h : f x=g <;> simp [h]
  right_inv := by
    rintro ((_|⟨x,b⟩)|⟨x,b⟩)
    · rfl
    · simp [x.2]
    simp [x.2]

variable (D : Frame f)

theorem moves (q x) (h : f x ≠ f q) : f (D.mate q x) ≠ f q := by
  intro he
  have ha := (D.fixed q _).mpr he
  rw [D.inv q x] at ha
  exact h ((D.fixed q _).mp ha.symm)

def switch (q : X) (t : Bool) (x : Rest f (f q) × Bool) : Rest f (f q) × Bool :=
  (⟨D.mate q x.1.1,D.moves _ _ x.1.2⟩,x.2 ^^ t)

theorem invol (q t) : Function.Involutive (D.switch q t) := by
  rintro ⟨⟨x,hx⟩,b⟩
  simp [switch,D.inv q x]

theorem no_fixed (q t) (x) : D.switch q t x ≠ x := by
  intro e
  have he : D.mate q x.1.1 = x.1.1 := congrArg (fun y => y.1.1) e
  exact x.1.2 ((D.fixed _ _).mp he)

variable [Fintype X]

theorem outside (q t) :
    Single (fun a b : Cells (Rest f (f q)) =>
      D.mate q a.1.val=b.1.val ∧ (a.2.1 ^^ t) = b.2.1) := by
  apply (Partner.match_single (D.invol q t) (D.no_fixed q t)).along
    (Equiv.prodAssoc (Rest f (f q)) Bool Bool).symm
  exact fun _ _ h => Prod.ext (Subtype.ext h.1) h.2

end Frame

end SparseWH
