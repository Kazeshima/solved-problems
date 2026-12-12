import SparseWH.Square
import SparseWH.Combine

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Each class of a four-cycle system consists of pairwise vertex-disjoint
    squares. Isolated vertices in a class will receive diagonal phases. -/

variable {V : Type} [Fintype V] {n : ℕ}

structure Round (V : Type) where
  holes : Type
  blocks : Type
  [hfin : Fintype holes]
  [bfin : Fintype blocks]
  order : V ≃ Blocks.Class holes blocks

attribute [instance] Round.hfin Round.bfin

namespace Round

def covers (Q : Round V) (a b : V) := Blocks.shape _ _ (Q.order a) (Q.order b)

theorem single (Q : Round V) : Single Q.covers :=
  (Blocks.class_single _ _).along Q.order (fun _ _ h => h)

theorem two (Q : Round V) (a : V) (ha : ¬Q.covers a a) :
    (∑ b, if Q.covers a b then 1 else 0 : ℕ) = 2 := by
  unfold covers at *
  rw [Q.order.sum_comp (fun b => if Blocks.shape _ _ (Q.order a) b then 1 else 0)]
  rcases h : Q.order a with j|⟨i,x,y⟩
  · rw [h] at ha
    exact (ha rfl).elim
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_eq_single i]
  · cases x <;>
      simp [Blocks.shape,disjoint,copies,Blocks.cross,Fintype.sum_prod_type,Fintype.sum_bool] <;> decide
  · intro j _ hj
    refine sum_eq_zero fun b _ => if_neg ?_
    exact fun hb => hj (Eq.symm hb.1)
  simp

end Round

def Partitions {I : Type} (R : I → Round V) :=
  ∀ a b, a ≠ b → ∃! i, (R i).covers a b

variable {I : Type} [Fintype I]

theorem Partitions.all {R : I → Round V} (h : Partitions R)
    (len : 2*Fintype.card I = Fintype.card V+1) (a b : V) :
    ∃ i, (R i).covers a b := by
  by_cases hab : a=b
  · subst b
    by_contra! hnone
    have hc (b : V) : (∑ i, if (R i).covers a b then 1 else 0 : ℕ) ≤ 1 := by
      by_cases he : a=b
      · subst b
        simp [hnone]
      obtain ⟨i,hi,hu⟩ := h a b he
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        exact if_neg (mt (hu j) hj)
      simp
    have he := sum_le_sum (s := univ) (fun b _ => hc b)
    rw [sum_comm] at he
    simp_rw [fun i => (R i).two a (hnone i)] at he
    simp [Nat.mul_comm] at he
    omega
  exact (h a b hab).exists

theorem Partitions.witness {R : I → Round V} (h : Partitions R)
    (len : 2*Fintype.card I = Fintype.card V+1)
    (hn : Fintype.card V ≠ 0) : Witness V 2 := by
  choose P hP using fun i => (R i).single
  apply combine (R := fun _ => Fin (Fintype.card V)) (fun i => (P i).table hn)
    (fun i => (P i).thin hn)
  · intro a b
    obtain ⟨i,hi⟩ := h.all len a b
    exact ⟨i,hP _ _ _ hi⟩
  simp
  rw [← len]
  ring

theorem from_squares (hn : 0 < n) (R : I → Round (Fin n)) (h : Partitions R)
    (len : 2*Fintype.card I=n+1) : Achieves n 2 := by
  apply Witness.achieves hn
  exact h.witness (by simpa using len) (by simpa using hn.ne')

end SparseWH
