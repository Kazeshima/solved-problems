import SparseWH.Square
import SparseWH.Tracks
import SparseWH.Combine

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Quad

variable {I : Type} [Fintype I]

abbrev V (I : Type) := Sites (Points I)

def cut (I : Type) : V I ≃ Blocks.Class Unit I where
  toFun
    | none => .inl ()
    | some ((i,x),y) => .inr (i,x,y)
  invFun
    | .inl _ => none
    | .inr (i,x,y) => some ((i,x),y)
  left_inv := by rintro (_|⟨⟨i,x⟩,y⟩) <;> rfl
  right_inv := by rintro (_|⟨i,x,y⟩) <;> rfl

theorem solve (P : I → Packet (V I)) (hp : ∀ i, Thin 3 (P i).chart)
    (tip : ∀ i x u, (P i).covers none (some ((i,x),u)))
    (wing : ∀ i x u v, (P i).covers (some ((i,x),u)) (some ((i,x),v)))
    (other : ∀ i j x y u v, i ≠ j → ∃ k,
      (P k).covers (some ((i,x),u)) (some ((j,y),v))) : Witness (V I) 3 := by
  obtain ⟨Q,hQ⟩ := Blocks.class_single Unit I
  have hn : Fintype.card (V I) ≠ 0 := by simp [V,Sites]
  apply finish ((Q.pull (cut I)).table hn) (fun i => (P i).table hn)
    (fun j => ((Q.pull (cut I)).thin hn j).mono (by decide)) (fun i => (hp i).entry hn)
  · rintro (_|⟨⟨i,x⟩,u⟩) (_|⟨⟨j,y⟩,v⟩)
    · exact Or.inl (hQ (.inl ()) (.inl ()) rfl)
    · exact Or.inr ⟨j,tip _ _ _⟩
    · exact Or.inr ⟨i,Packet.covers_symm (tip _ _ _)⟩
    by_cases hij : i=j
    · subst j
      by_cases hxy : x=y
      · subst y
        exact Or.inr ⟨i,wing _ _ _ _⟩
      exact Or.inl (hQ (.inr (i,x,u)) (.inr (i,y,v)) ⟨rfl,hxy⟩)
    exact Or.inr (other i j x y u v hij)
  simp [V,Sites,Points]
  ring

theorem schedule {R : I → Route (Points I)} (h : Schedule R)
    (hr : ∀ i, Prepared (R i)) : Witness (V I) 3 := by
  choose P hP using fun i => tracks (h.full i) (hr i)
  apply solve P (fun i => (hP i).thin)
  · exact fun i x u => by simpa only [h.hole] using (hP i).tip x u
  · exact fun i x u v => by simpa only [h.hole] using (hP i).pair x u v
  intro i j x y u v hij
  obtain ⟨k,hk⟩ := h.all (i,x) (j,y) hij
  exact ⟨k,(hP k).both hk u v⟩

theorem small : Witness (V PUnit.{1}) 3 := by
  let e : V PUnit.{1} ≃ Bow.X :=
    Equiv.optionCongr ((Equiv.punitProd Bool).prodCongr (Equiv.refl Bool))
  obtain ⟨P,k,hP⟩ := Bow.slim
  apply solve (fun _ => P.pull e) (fun _ => k.pull e)
  · exact fun _ x u => hP none (some (x,u)) True.intro
  · exact fun _ x u v => hP (some (x,u)) (some (x,v)) rfl
  exact fun _ _ _ _ _ _ h => (h (Subsingleton.elim _ _)).elim

end Quad

end SparseWH
