import Cycle.Near

/-!
# A uniform bound from the largest single gain

If every interval gain were too small, an interval with two existing turns
would lose at least the maximum gain. For overlapping intervals we exchange
their right endpoints. For disjoint intervals we can flip both at once.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

structure Window (n : Nat) (E : Nat → Prop) (x y : Nat) : Prop where
  lt : x < y
  le : y ≤ n
  left : E x
  right : E y

structure Cap (n : Nat) (E : Nat → Prop) (h p : Path) (e : Bool) (d M : Int) : Prop
    extends Near n E h p e d where
  nonneg : 0 ≤ M
  smallGain : M < d
  bound : ∀ i j, Window n E i j → gain p e i j ≤ M
  attained : 0 < M → ∃ i j, Window n E i j ∧ gain p e i j = M

variable {d M : Int}

theorem Near.cap (hn : Near n E h p e d)
    (ht : ∀ i j, Window n E i j → gain p e i j < d) :
    ∃ M, Cap n E h p e d M := by
  by_cases he : ∃ t : Nat × Nat, Window n E t.1 t.2 ∧ 0 < gain p e t.1 t.2
  · obtain ⟨⟨a,b⟩,⟨hw,hg⟩,hm⟩ :=
      greatest (fun t : Nat × Nat => gain p e t.1 t.2) he d
        (fun _ hw => Int.le_of_lt (ht _ _ hw.1))
    change Window n E a b at hw
    change 0 < gain p e a b at hg
    refine ⟨_,hn,Int.le_of_lt hg,ht _ _ hw,?_,fun _ => ⟨_,_,hw,rfl⟩⟩
    intro i j hij
    by_cases hpos : 0 < gain p e i j
    · exact hm (i,j) ⟨hij,hpos⟩
    omega
  · refine ⟨0,hn,by omega,hn.pos,?_,fun h => False.elim (by omega)⟩
    intro i j hij
    by_cases hpos : 0 < gain p e i j
    · exact False.elim (he ⟨(i,j),hij,hpos⟩)
    omega

theorem Cap.one_active (hc : Cap n E h p e d M) (hxy : x ≤ y) (hy : y ≤ n)
    (ex : E x) (ey : E y) (hs : step p x = true ∨ step p y = true) :
    gain p e x y ≤ 0 := by
  by_cases hlt : x < y
  · exact hc.small hlt hy ex ey hs (Int.lt_of_le_of_lt (hc.bound _ _ ⟨hlt,hy,ex,ey⟩)
      hc.smallGain)
  obtain rfl : x = y := by omega
  rw [gain_self]
  omega

theorem Cap.two_active (hc : Cap n E h p e d M) (hw : Window n E x y)
    (bx : step p x = true) (by' : step p y = true) :
    gain p e x y + M ≤ 0 := by
  obtain ⟨hxy,hy,ex,ey⟩ := hw
  have hn := hc.one_active (Nat.le_of_lt hxy) hy ex ey (Or.inl bx)
  by_cases hpos : 0 < M
  · obtain ⟨i,j,⟨hij,hj,ei,ej⟩,he⟩ := hc.attained hpos
    by_cases hd : j < x ∨ y < i
    · have := hc.smallGain
      have := hc.separated hij hj ei ej hxy hy ex ey bx by' hd (by omega)
      omega
    have := hc.one_active (by omega : i ≤ y) hy ei ey (Or.inr by')
    have := hc.one_active (by omega : x ≤ j) hj ex ej (Or.inl bx)
    unfold gain at *
    omega
  omega

theorem Cap.scale (hc : Cap n E h p e d M) (hw : Window n E x y) :
    2 * gain p e x y ≤ M * (2 - 2 * (bit (step p x) : Int) - 2 * bit (step p y)) := by
  have hn := hc.bound _ _ hw
  have hz := hc.nonneg
  have ha := hc.one_active (Nat.le_of_lt hw.lt) hw.le hw.left hw.right
  have hb := hc.two_active hw
  cases bx : step p x <;> cases by' : step p y
  · simp only [bit_false]
    rw [show (2:Int)-2*(↑(0:Nat):Int)-2*↑(0:Nat) = 1+1 by omega, Int.mul_add, Int.mul_one]
    omega
  · have := ha (Or.inr by')
    simp [bit]
    omega
  · have := ha (Or.inl bx)
    simp [bit]
    omega
  · have := hb bx by'
    simp only [bit_true, show (↑(1:Nat):Int) = 1 by rfl, Int.mul_one]
    rw [show (2:Int)-2-2 = -(1+1) by omega, Int.mul_neg, Int.mul_add, Int.mul_one]
    omega

theorem Cap.budget (hc : Cap n E h p e d M) :
    M * ((turns n h : Int) - turns n p) = M+M := by
  by_cases hpos : 0 < M
  · obtain ⟨i,j,⟨hij,hj,ei,ej⟩,he⟩ := hc.attained hpos
    have hz := hc.smallGain
    have := hc.two_less hij hj ei ej (by omega) (by omega)
    rw [show (turns n h : Int) - turns n p = 1+1 by omega, Int.mul_add, Int.mul_one]
  have := hc.nonneg
  obtain rfl : M = 0 := by omega
  simp

end Hughes.Cycle
