import PauliPeriod.Flags
import PauliPeriod.Control

/-! Flags for binary control and reversible second-order updates. -/

namespace PauliPeriod.Flag

variable {V ι : Type} [AddCommGroup V] (D : Flag V ι)

def prepend : Flag (Bit × V) (Option ι) where
  size := D.size+1
  rank i := i.elim 0 (fun j => D.rank j + 1)
  bound i := by
    cases i with
    | none => exact Nat.succ_pos _
    | some j => exact Nat.succ_lt_succ (D.bound j)
  bit i x := i.elim x.1 (fun j => D.bit j x.2)
  add i x y := by
    cases i with
    | none => rfl
    | some j => exact D.add j x.2 y.2
  sep x y e := Prod.ext (e none) (D.sep _ _ (fun j => e (.some j)))

variable {D} {p : Equiv.Perm V}

theorem tri_blocks {F : Bit → Equiv.Perm V} (t : ∀ c, D.Tri (F c)) :
    D.prepend.Tri (blocks F) := by
  rintro (_|i) ⟨c,x⟩ ⟨d,y⟩ e
  · exact (cancel c).trans (cancel d).symm
  · have g : c = d := e none (Nat.succ_pos _)
    subst d
    exact t c i x y (fun j l => e (.some j) (Nat.succ_lt_succ l))

theorem Tri.controlled (t : D.Tri p) : D.prepend.Tri (control p) := by
  apply tri_blocks
  intro c
  split
  · exact tri_one _
  · exact t

variable (D)

def double : Flag (V × V) (Bool × ι) where
  size := 2*D.size
  rank i := 2*D.rank i.2 + if i.1 then 1 else 0
  bound i := by have := D.bound i.2; split <;> omega
  bit i x := if i.1 then D.bit i.2 x.2 else D.bit i.2 (x.1+x.2)
  add i x y := by
    split
    · exact D.add _ _ _
    · simp only [Prod.fst_add,Prod.snd_add,D.add]
      abel
  sep x y e := by
    have a : x.2 = y.2 := D.sep _ _ (fun i => e (true,i))
    have b : x.1 + x.2 = y.1 + y.2 := D.sep _ _ (fun i => e (false,i))
    rw [a] at b
    exact Prod.ext (add_right_cancel b) a

variable {D} [Module Bit V]

theorem Lower.paired {F : V → V} (t : D.Lower F) :
    D.double.Tri (pair F) := by
  rintro ⟨k,i⟩ x y e
  have g : D.bit i (F x.2) = D.bit i (F y.2) := by
    apply t
    intro j l
    exact e (true,j) (by simp only [double]; split <;> omega)
  cases k
  · change D.bit i (x.2+(x.1+F x.2)) + D.bit i (x.1+x.2) =
      D.bit i (y.2+(y.1+F y.2)) + D.bit i (y.1+y.2)
    rw [show x.2+(x.1+F x.2) = x.1+x.2+F x.2 by abel,
      show y.2+(y.1+F y.2) = y.1+y.2+F y.2 by abel,D.add _ _ (F _),
      D.add _ _ (F _),g, add_right_comm,cancel,zero_add,add_right_comm,cancel,zero_add]
  · have a : D.bit i (x.1+x.2) = D.bit i (y.1+y.2) :=
      e (false,i) (by simp [double])
    change D.bit i (x.1+F x.2) + D.bit i x.2 = D.bit i (y.1+F y.2) + D.bit i y.2
    rw [D.add,D.add] at a
    rw [D.add,D.add,g,add_right_comm,add_right_comm (D.bit i y.1),a]

theorem tri_select {G : Bit → V → V} (t : ∀ c, D.Lower (G c)) :
    D.double.prepend.Tri (selectGate G) :=
  tri_blocks (F := fun c => pair (G c)) (fun c => (t c).paired)

end PauliPeriod.Flag
