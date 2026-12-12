import SparseWH.Frame

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Frame

variable {X G : Type} [Fintype X] [Fintype G]

abbrev Local (f : X → G) (g : G) :=
  Seed (Cells (Group f g)) (Group f g × Bool)

variable {f : X → G}

def unpack (f : X → G) (g : G) : {x : Cells X // f x.1 = g} ≃ Cells (Group f g) where
  toFun x := (⟨x.1.1,x.2⟩,x.1.2)
  invFun x := ⟨(x.1.1,x.2),x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : ∀ g, Local f g)

def leftOver (a b : Cells X) : Prop :=
  ∃ (g : G) (h : f a.1=g) (k : f b.1=g),
    (S g).short.M (⟨a.1,h⟩,a.2) (⟨b.1,k⟩,b.2) ≠ 0

theorem collect_last : Single (leftOver S) := by
  apply Single.gather (fun a : Cells X => f a.1)
  · rintro a b ⟨g,h,k,_⟩
    exact h.trans k.symm
  intro g
  refine ⟨(S g).short.pull (unpack f g),?_⟩
  rintro a b ⟨i,h,k,hab⟩
  have he : i=g := h.symm.trans a.2
  cases he
  exact hab

omit [Fintype G] in
theorem choose_local (f : X → G) (h : ∀ g, Kit (Fintype.card (Group f g))) (g : G) :
    Nonempty (Local f g) :=
  (h g).use (by simp [Cells];ring) (by simp;ring)

end Frame

end SparseWH
