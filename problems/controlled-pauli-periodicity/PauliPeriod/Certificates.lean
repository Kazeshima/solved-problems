import PauliPeriod.Network

/-! Explicit flag certificates for every size. -/

namespace PauliPeriod

def beltFlag (m : ℕ) : Flag (Line m) (Fin (m+1)) where
  size := m+1
  rank i := i.val
  bound i := i.isLt
  bit i x := x i
  add _ _ _ := rfl
  sep _ _ e := funext e

theorem lower_belt (m : ℕ) : (beltFlag m).Lower (conveyor m) := by
  rintro ⟨i,l⟩ x y e
  cases i with
  | zero => rfl
  | succ i =>
    change conveyor m x _ = conveyor m y _
    rw [conveyor_succ _ i (by omega),conveyor_succ _ i (by omega)]
    exact e ⟨i,by omega⟩ (Nat.lt_succ_self _)

def wireRank {m : ℕ} : Wire m → ℕ
  | .inl i => i.val
  | .inr (.inl i) => m+2*i.val
  | .inr (.inr i) => m+2*i.val+1

def wireFlag (m : ℕ) : Flag (Reg m) (Wire m) where
  size := 3*m+1
  rank := wireRank
  bound i := by
    rcases i with i|i|i <;> simp only [wireRank] <;> omega
  bit i x := x i
  add _ _ _ := rfl
  sep _ _ e := funext e

variable {m n j : ℕ} {x y : Reg m}

theorem z_match (e : (wireFlag m).Agree n x y) (l : j ≤ n) : z x j = z y j := by
  unfold z
  split
  · exact e (.inl ⟨j-1,by omega⟩) (by simp only [wireFlag,wireRank]; omega)
  · rfl

theorem z_shared (e : (wireFlag m).Agree n x y) (l : m ≤ n) (i : ℕ) :
    z x i = z y i := by
  unfold z
  split
  · exact e (.inl ⟨i-1,by omega⟩) (by simp only [wireFlag,wireRank]; omega)
  · rfl

theorem a_match (e : (wireFlag m).Agree n x y) (l : m+2*j ≤ n) : a x j = a y j := by
  unfold a
  split
  · exact e (.inr (.inr ⟨j-1,by omega⟩)) (by simp only [wireFlag,wireRank]; omega)
  · exact z_shared e (by omega) _

theorem lower_f (m : ℕ) : (wireFlag m).Lower f := by
  rintro (i|i|i) x y e
  · exact z_match e le_rfl
  · change (wireFlag m).Agree (m+2*i.val) x y at e
    exact congrArg₂ (· * ·) (a_match e le_rfl) (z_shared e (by omega) _)
  · change (wireFlag m).Agree (m+2*i.val+1) x y at e
    exact congrArg₂ (· * ·) (e (.inr (.inl i.castSucc)) (Nat.lt_succ_self _))
      (a_match e (by omega))

theorem main_member (m : ℕ) :
    ∃ k, Level (pauli _) k (Mon.pure (control (mainGate m))) :=
  (lower_f m).paired.controlled.member

theorem switch_member (m : ℕ) :
    ∃ k, Level (pauli _) k (Mon.pure (control (switch (f (m := m))))) :=
  (Flag.tri_select (lower_f m).long).controlled.member

theorem belt_member (m : ℕ) :
    ∃ k, Level (pauli _) k (Mon.pure (control (selectGate (halves (conveyor m))))) :=
  (Flag.tri_select (lower_belt m).short).controlled.member

end PauliPeriod
