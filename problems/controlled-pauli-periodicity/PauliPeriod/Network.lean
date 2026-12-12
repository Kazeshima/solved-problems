import PauliPeriod.Lift
import PauliPeriod.Belt

/-! Internal order X,Y on the short array and Y,S,Z,X on the long one. -/

namespace PauliPeriod.Flag

variable {V ι : Type} [AddCommGroup V] [Module Bit V] (D : Flag V ι)

omit [Module Bit V] in
theorem bit_zero (i : ι) : D.bit i 0 = 0 := by
  simpa only [zero_add, cancel] using D.add i 0 0

theorem bit_smul (i : ι) (c : Bit) (x : V) : D.bit i (c • x) = c * D.bit i x := by
  rcases bit_cases c with rfl | rfl <;> simp [bit_zero]

def short : Flag (V × V) (ι ⊕ ι) where
  size := 2*D.size
  rank := Sum.elim (fun i => 2*D.rank i) (fun i => 2*D.rank i+1)
  bound i := by
    rcases i with i|i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> have := D.bound i <;> omega
  bit := Sum.elim (fun i x => D.bit i x.1) (fun i x => D.bit i x.2)
  add i x y := by
    rcases i with i|i
    · exact D.add i x.1 y.1
    · exact D.add i x.2 y.2
  sep x y e := Prod.ext (D.sep _ _ (fun i => e (.inl i))) (D.sep _ _ (fun i => e (.inr i)))

def long : Flag (Bank V) (ι ⊕ ι ⊕ ι ⊕ ι) where
  size := 4*D.size
  rank := Sum.elim (fun i => 4*D.rank i+3)
    (Sum.elim (fun i => 4*D.rank i)
      (Sum.elim (fun i => 4*D.rank i+1) (fun i => 4*D.rank i+2)))
  bound i := by
    rcases i with i|i|i|i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
      have := D.bound i <;> omega
  bit := Sum.elim (fun i x => D.bit i x.1)
    (Sum.elim (fun i x => D.bit i x.2.1)
      (Sum.elim (fun i x => D.bit i x.2.2.1) (fun i x => D.bit i x.2.2.2)))
  add i x y := by
    rcases i with i|i|i|i
    · exact D.add i x.1 y.1
    · exact D.add i x.2.1 y.2.1
    · exact D.add i x.2.2.1 y.2.2.1
    · exact D.add i x.2.2.2 y.2.2.2
  sep x y e := Prod.ext (D.sep _ _ (fun i => e (.inl i)))
    (Prod.ext (D.sep _ _ (fun i => e (.inr (.inl i))))
      (Prod.ext (D.sep _ _ (fun i => e (.inr (.inr (.inl i)))))
        (D.sep _ _ (fun i => e (.inr (.inr (.inr i)))))))

variable {D}

theorem Lower.short {R : V →ₗ[Bit] V} (t : D.Lower R) (c : Bit) :
    D.short.Lower (halves R c) := by
  rintro (i|i) x y e
  · change D.bit i (c • R x.2) = D.bit i (c • R y.2)
    rw [bit_smul,bit_smul]
    congr 1
    apply t
    intro j l
    exact e (.inr j) (by simp only [Flag.short,Sum.elim_inl,Sum.elim_inr]; omega)
  · change D.bit i ((1+c) • x.1) = D.bit i ((1+c) • y.1)
    rw [bit_smul,bit_smul]
    exact congrArg ((1+c) * ·) (e (.inl i) (by simp [Flag.short]))

theorem Lower.long {F : V → V} (t : D.Lower F) (c : Bit) :
    D.long.Lower (wiring F c) := by
  rintro (i|i|i|i) x y e
  · change D.bit i ((1+c) • x.2.2.2) = D.bit i ((1+c) • y.2.2.2)
    rw [bit_smul,bit_smul]
    exact congrArg ((1+c) * ·) (e (.inr (.inr (.inr i))) (by simp [Flag.long]))
  · change D.bit i (F x.1) = D.bit i (F y.1)
    apply t
    intro j l
    exact e (.inl j) (by simp only [Flag.long,Sum.elim_inl,Sum.elim_inr]; omega)
  · exact e (.inr (.inl i)) (by simp [Flag.long])
  · change D.bit i (c • x.2.2.1) = D.bit i (c • y.2.2.1)
    rw [bit_smul,bit_smul]
    exact congrArg (c * ·) (e (.inr (.inr (.inl i))) (by simp [Flag.long]))

end PauliPeriod.Flag
