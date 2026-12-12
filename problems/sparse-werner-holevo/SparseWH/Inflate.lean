import SparseWH.EndClass

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Frame

variable {X G : Type} [Fintype X] [Fintype G] {f : X → G}

abbrev Palette (f : X → G) := Σ g, Group f g × Bool

def colors (f : X → G) : Palette f ≃ X × Bool where
  toFun p := (p.2.1.val,p.2.2)
  invFun x := ⟨f x.1,⟨x.1,rfl⟩,x.2⟩
  left_inv := by
    rintro ⟨g,⟨x,h⟩,t⟩
    subst g
    rfl
  right_inv _ := rfl

variable (D : Frame f) (S : ∀ g, Local f g)

omit [Fintype G] in
theorem outer (g : G) (x : Group f g) (t : Bool) :
    Single (fun a b : Cells (Rest f g) =>
      D.mate x.val a.1.val=b.1.val ∧ (a.2.1 ^^ t) = b.2.1) := by
  obtain ⟨x,h⟩ := x
  subst g
  exact D.outside x t

include D S in
theorem inflate : Nonempty (Seed (Cells X) (Palette f)) := by
  obtain ⟨Q,hQ⟩ := collect_last S
  choose L hL using D.outer
  let P (p : Palette f) := (((S p.1).long p.2).join
    (L p.1 p.2.1 p.2.2)).pull (order f p.1)
  refine ⟨⟨Q,P,?_,?_⟩⟩
  · rintro ⟨x,b⟩
    obtain ⟨i,hi⟩ := (S (f x)).tip (⟨x,rfl⟩,b)
    refine ⟨⟨f x,i⟩,?_⟩
    simpa [P,order,Light.pull,Light.join,Light.block] using hi
  rintro ⟨x,b,u⟩ ⟨y,c,v⟩
  by_cases h : f x=f y
  · rcases (S (f y)).pair (⟨x,h⟩,b,u) (⟨y,rfl⟩,c,v) with he|⟨i,hi⟩
    · exact Or.inl (hQ _ _ ⟨f y,h,rfl,he⟩)
    refine Or.inr ⟨⟨f y,i⟩,?_⟩
    simpa [P,order,Light.pull,Light.join,Light.block,h] using hi
  obtain ⟨z,hz⟩ := D.meet x y h
  have hx : f x ≠ f z := by
    intro he
    have e := (D.fixed z _).mpr he
    exact h (congrArg f (e.symm.trans hz))
  have hy : f y ≠ f z := hz ▸ D.moves z x hx
  let t := b ^^ c
  have ht : (b ^^ t)=c := by simp [t]
  have hi := hL (f z) ⟨z,rfl⟩ t (⟨x,hx⟩,b,u) (⟨y,hy⟩,c,v) ⟨hz,ht⟩
  refine Or.inr ⟨⟨f z,⟨z,rfl⟩,t⟩,?_⟩
  simpa [P,order,Light.pull,Light.join,Light.block,hx,hy] using hi

include D in
theorem assemble (h : ∀ g, Kit (Fintype.card (Group f g))) :
    Kit (Fintype.card X) := by
  let S := fun g => Classical.choice (choose_local f h g)
  obtain ⟨U⟩ := D.inflate S
  refine ⟨U.pull (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_)⟩
  · simp [Cells]
    ring
  rw [Fintype.card_congr (colors f)]
  simp
  ring

end Frame

end SparseWH
