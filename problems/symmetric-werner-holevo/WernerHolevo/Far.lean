import WernerHolevo.Switch

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

def parity (m : ℕ) := decide (m%2 = 1)

theorem parity_flip {m n : ℕ} (h : n%2=1) : parity (m+n) = !parity m := by
  unfold parity
  by_cases k : m%2=1
  · have hn : (m+n)%2≠1 := by omega
    simp [k,hn]
  have hn : (m+n)%2=1 := by omega
  simp [k,hn]

theorem parity_succ (m : ℕ) : parity (m+1) = !parity m := parity_flip rfl

variable {t : ℕ}

abbrev Length (t : ℕ) := 2*(2*t+3)

def far (t : ℕ) (j : Fin (Length t)) : Spot t := (some (j.val : Z t), parity j.val)

def farRow (t : ℕ) : Route (Spot t) where
  hole b := (none,b)
  k := Length t
  hk := by unfold Length; omega
  path := far t
  rest := Outside.empty _

def farAt (x : Z t) (u : Bool) : Fin (Length t) :=
  ⟨if parity x.val = u then x.val else x.val + (2*t+3), by
    have := ZMod.val_lt x
    unfold Length
    split <;> omega⟩

theorem far_at (x : Z t) (u : Bool) : far t (farAt x u) = (some x,u) := by
  simp only [far,farAt]
  split
  · rename_i h
    rw [ZMod.natCast_zmod_val,h]
  rename_i h
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,
    parity_flip (n := 2*t+3) (by omega)]
  cases hx : parity x.val <;> cases u <;> simp_all

theorem far_succ (j : Fin (Length t)) :
    far t (finRotate (Length t) j) =
    (some ((j.val : Z t)+1),!parity j.val) := by
  simp only [far,Ports.turn_val]
  split
  · rw [Nat.cast_add,Nat.cast_one,parity_succ]
  rename_i h
  have he : j.val+1=Length t := by omega
  rw [← Nat.cast_one (R := Z t),← Nat.cast_add,← parity_succ,he]
  have h0 : (↑(Length t) : Z t) = 0 := by
    unfold Length
    rw [Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hp : parity (Length t) = false := by
    simp [parity,Length]
  rw [h0,hp]
  rfl

theorem far_next (x : Z t) (u : Bool) :
    far t (finRotate (Length t) (farAt x u)) = (some (x+1),!u) := by
  have h := far_at x u
  simp only [far,Prod.mk.injEq,Option.some.injEq] at h
  rw [far_succ,h.1,h.2]

theorem far_full (t : ℕ) : (farRow t).Full where
  amount := by
    change 2 + Length t + Fintype.card Empty = _
    simp [Spot,Points,Color,cardZ,Length]
    omega
  spreads := by
    rintro ⟨(_|x),u⟩
    · exact Or.inl ⟨u,rfl⟩
    exact Or.inr (Or.inl ⟨farAt x u,far_at x u⟩)

theorem far_edge (x : Z t) (u : Bool) : (farRow t).edge
    (some x,u) (some (x+1),!u) :=
  Or.inl ⟨farAt x u,_,Or.inl rfl,far_at x u,far_next x u⟩

end Rounds

end WernerHolevo
