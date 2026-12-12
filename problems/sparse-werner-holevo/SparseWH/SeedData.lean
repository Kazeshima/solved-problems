import SparseWH.Positions

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Plan

structure Data where
  slot : ℕ
  back : ℕ
  which : ℕ

namespace Data

variable {h : ℕ} (D : Data)

def get (h v a b : ℕ) := (v >>> (6*((4*h+1)*a+b)))%64
def place (h i x : ℕ) := get h D.slot i x
def pickRow (h x y : ℕ) := get h D.which x y
def check (h : ℕ) : Prop :=
  (∀ i : Fin (2*h), ∀ x : Fin (4*h+1),
     D.place h i x < 4*h+1 ∧ get h D.back i (D.place h i x) = x.val) ∧
  (∀ x : Fin (4*h),
     D.place h (2*h) x < 4*h ∧ get h D.back (2*h) (D.place h (2*h) x) = x.val) ∧
  (∀ x : Fin (4*h),
    let i := D.pickRow h (4*h) x
    i < 2*h ∧ joined h (D.place h i (4*h)) (D.place h i x)) ∧
  (∀ x y : Fin (4*h),
    let i := D.pickRow h x y
    (if i=2*h then joined (h/2) (D.place h i x) (D.place h i y) else
       i < 2*h ∧ joined h (D.place h i x) (D.place h i y)))

def code : Option (Fin (4*h)) → ℕ
  | none => 4*h
  | some x => x.val

theorem code_lt (x : Option (Fin (4*h))) : code x < 4*h+1 := by
  cases x <;> simp only [code] <;> omega

theorem code_inj : Function.Injective (code (h := h)) := by
  rintro (_|x) (_|y) he <;> simp only [code] at he <;> first | rfl | omega | exact congrArg some (Fin.ext he)

theorem regular (ok : D.check h) (i : Fin (2*h)) :
    Single (fun a b : Option (Fin (4*h)) =>
      joined h (D.place h i (code a)) (D.place h i (code b))) := by
  apply single h 1
  · intro a
    exact (ok.1 i ⟨_,code_lt a⟩).1
  · intro a b he
    apply code_inj
    have ha := (ok.1 i ⟨_,code_lt a⟩).2
    have hb := (ok.1 i ⟨_,code_lt b⟩).2
    exact ha.symm.trans ((congrArg (get h D.back i) he).trans hb)
  simp

theorem last (ok : D.check h) :
    Single (fun a b : Fin (4*h) =>
      joined (h/2) (D.place h (2*h) a) (D.place h (2*h) b)) := by
  apply single (h/2) (4*h-4*(h/2))
  · intro a
    have := (ok.2.1 a).1
    omega
  · intro a b he
    exact Fin.ext ((ok.2.1 a).2.symm.trans ((congrArg (get h D.back (2*h)) he).trans (ok.2.1 b).2))
  rw [Fintype.card_fin]
  omega

theorem kit (ok : D.check h) : Kit h := by
  choose L hL using D.regular ok
  obtain ⟨Q,hQ⟩ := D.last ok
  refine ⟨Q,L,?_,?_⟩
  · intro x
    obtain ⟨hi,hp⟩ := ok.2.2.1 x
    exact ⟨⟨_,hi⟩,hL _ _ _ hp⟩
  intro x y
  have he := ok.2.2.2 x y
  dsimp only at he
  split at he
  · rename_i h
    rw [h] at he
    exact Or.inl (hQ _ _ he)
  exact Or.inr ⟨⟨_,he.1⟩,hL _ _ _ he.2⟩

end Data
end Plan

end SparseWH
