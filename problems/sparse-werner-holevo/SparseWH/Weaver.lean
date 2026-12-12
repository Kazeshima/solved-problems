import SparseWH.LoomData

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

namespace Certificate.Data

variable {m : ℕ} (D : Data m) (h : D.check)

include h

theorem ok {q : ℕ} (hq : q<rows m) (a : Whole m) :
    D.pos q (key a) < count m :=
  (h.1 ⟨q,hq⟩ ⟨_,bound a⟩).1

theorem inj {q : ℕ} (hq : q<rows m) : Function.Injective (D.pos q ∘ key (m:=m)) := by
  intro x y he
  apply inject
  exact ((h.1 ⟨q,hq⟩ ⟨_,bound x⟩).2).symm.trans
    ((congrArg (read (count m) D.back q) he).trans (h.1 ⟨q,hq⟩ ⟨_,bound y⟩).2)

def lay {q : ℕ} (hq : q<rows m) : Grid (Whole m) where
  Cell := Fin (3*m)
  order := Equiv.ofBijective (fun x => place m _ (D.ok h hq x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y he => D.inj h hq (place_inj _ _ he),?_⟩
    simp [Whole,F,X,Loops.Square.X]
    ring)

theorem last_bound (t : Bool) (x : F m) : D.pos (6*m+t.toNat) x.val < 12*m := by
  have he := h.2.2.1 t ⟨x.val,by unfold count;omega⟩
  simpa only [if_pos x.isLt] using he

def tail (t : Bool) : Strip (F m) where
  Cell := Fin (3*m)
  order := Equiv.ofBijective (fun x => square m _ (D.last_bound h t x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y he
      have hh := D.inj h (q:=6*m+t.toNat) (by cases t <;> simp [rows])
        (a₁ := .inr x) (a₂ := .inr y) (square_inj _ _ he)
      exact Sum.inr.inj hh
    simp [F,Loops.Square.X]
    ring)

theorem extension (t : Bool) (x : Whole m) :
    place m _ (D.ok h (q:=6*m+t.toNat) (by cases t <;> simp [rows]) x) =
    ((D.tail h t).cap).order x := by
  rcases x with x|x
  · have hh := h.2.2.1 t ⟨12*m+x.val,by unfold count;omega⟩
    have e : D.pos (6*m+t.toNat) (12*m+x.val) = 12*m+x.val := by
      simpa only [if_neg (show ¬12*m+x.val<12*m by omega)] using hh
    simp only [key,place,e,dif_neg (show ¬12*m+x.val<12*m by omega)]
    change Sum.inl _ = Sum.inl x
    congr 1
    ext
    simp
  simp only [key,place,dif_pos (D.last_bound h t x)]
  rfl

def loom : Loom (F m) (A m) (A m) where
  dual i t := D.lay h (q:=2*i.val+t.toNat) (by cases t <;> simp [rows] <;> omega)
  plain i := D.lay h (q:=4*m+i.val) (by unfold rows;omega)
  last := D.tail h
  agree := by
    intro i a
    exact labels (D.ok h (q:=2*i.val+1) (by unfold rows;omega) a)
      (D.ok h (q:=2*i.val) (by unfold rows;omega) a) (h.2.1 i ⟨key a,bound a⟩)
  cover := by
    intro x y
    let q := read (count m) D.which (key x) (key y)
    have hq : q < rows m := (h.2.2.2 ⟨_,bound x⟩ ⟨_,bound y⟩).1
    have he (t : Bool) (ht : t=true ↔ q<4*m ∨ 6*m≤q) :
        edge _ t (place m _ (D.ok h hq x)) (place m _ (D.ok h hq y)) :=
      use _ _ t ht (h.2.2.2 ⟨_,bound x⟩ ⟨_,bound y⟩).2
    by_cases h1 : q < 4*m
    · obtain ⟨i,t,hi⟩ : ∃ (i : A m) (t : Bool), q=2*i.val+t.toNat := by
        refine ⟨⟨q/2,by omega⟩,?_⟩
        by_cases ha : q%2=1
        · exact ⟨true,by simp;omega⟩
        exact ⟨false,by simp;omega⟩
      have hh := he true (by simp [h1])
      simp only [hi] at hh
      exact Or.inl ⟨i,t,hh⟩
    by_cases h2 : q < 6*m
    · let i : A m := ⟨q-4*m,by omega⟩
      have hi : q=4*m+i.val := by simp [i];omega
      have hh := he false (by simp;omega)
      simp only [hi] at hh
      exact Or.inr (Or.inl ⟨i,hh⟩)
    obtain ⟨t,ht⟩ : ∃ t : Bool, q=6*m+t.toNat := by
      unfold rows at hq
      by_cases he : q=6*m
      · exact ⟨false,he⟩
      exact ⟨true,by simp;omega⟩
    have hh := he true (by simp;omega)
    simp only [ht,D.extension h] at hh
    exact Or.inr (Or.inr ⟨t,hh⟩)

end Certificate.Data

end Triad

end SparseWH
