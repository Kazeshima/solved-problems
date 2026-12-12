import SparseWH.Kit
import SparseWH.Square

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Encode a class by giving each vertex one position in an ordered
    list of squares followed by a list of unused vertices. -/

namespace Plan

def bit (a : ℕ) := decide (a%2=1)

def joined (c p q : ℕ) : Prop :=
  if p < 4*c then p/4=q/4 ∧ bit (p/2) ≠ bit (q/2) else p=q

instance (c p q : ℕ) : Decidable (joined c p q) := by
  unfold joined
  infer_instance

abbrev Class (c h : ℕ) := Blocks.Class (Fin h) (Fin c)

def pos (c h : ℕ) (p : ℕ) (hp : p < 4*c+h) : Class c h :=
  if he : p<4*c then .inr (⟨p/4,by omega⟩,bit (p/2),bit p)
  else .inl ⟨p-4*c,by omega⟩

theorem pos_inj (c h p q : ℕ) (hp : p < 4*c+h) (hq : q < 4*c+h)
    (he : pos c h p hp = pos c h q hq) : p=q := by
  simp only [pos] at he
  split_ifs at he <;>
    simp [Fin.ext_iff,bit] at he <;> omega

theorem linked (c h p q : ℕ) (hp : p < 4*c+h) (hq : q < 4*c+h)
    (he : joined c p q) :
    Blocks.shape _ _ (pos c h p hp) (pos c h q hq) := by
  unfold joined at he
  unfold pos
  split_ifs at * <;>
    simp [Blocks.shape,disjoint,copies,Blocks.cross,Fin.ext_iff] <;> first | omega | exact he

variable {V : Type} [Fintype V]

theorem single (c h : ℕ) (f : V → ℕ) (hb : ∀ a, f a < 4*c+h)
    (hi : Function.Injective f) (hc : Fintype.card V=4*c+h) :
    Single (fun a b => joined c (f a) (f b)) := by
  let g (a : V) := pos c h (f a) (hb a)
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun a b he => hi (pos_inj _ _ _ _ _ _ he),by
      simp [Class,Blocks.Class,Loops.Square.X,hc]; omega⟩
  apply (Blocks.class_single _ _).along (Equiv.ofBijective g hg)
  exact fun a b he => linked _ _ _ _ (hb a) (hb b) he

end Plan

end SparseWH
