import ConvexPatterns.Tracks

/-! Disjoint labels and a residue class left for the increasing part. -/
namespace ConvexPatterns

variable {r t u i j e d : ℕ}

theorem quad_residue (e i : ℕ) (he : e ≤ 1) :
    (3+i*(i+e))%8 ≠ 0 ∧ (3+i*(i+e))%4 ≠ 2 := by
  have ha : ∀ n : Fin 8, ∀ b : Fin 2,
      (3+n.val*(n.val+b.val))%8 ≠ 0 ∧ (3+n.val*(n.val+b.val))%4 ≠ 2 := by decide
  have hb := ha ⟨i%8, Nat.mod_lt _ (by decide)⟩ ⟨e,by omega⟩
  have hc : i*(i+e) = i%8*(i%8+e) + 8*(i/8*(i+i%8+e)) := by
    have hh := Nat.mod_add_div i 8
    nlinarith [congrArg (fun z => z*(i+i%8+e)) hh]
  dsimp only at hb
  omega

theorem quad_guard (t r e i : ℕ) (he : e ≤ 1) :
    (floorAt r t + i*(i+e))%8 ≠ 0 ∧ (floorAt r t + i*(i+e))%4 ≠ 2 := by
  have hh : floorAt r t = 16*(t*(stride r+4)*(r+1))+3 := by
    unfold floorAt width stride
    ring
  have hr := quad_residue e i he
  rw [hh]
  omega

theorem linear_guard (t r e i : ℕ) :
    (t*width r + (i+e)*stride r + residue t e)%8 = 0 := by
  have hh : t*width r + (i+e)*stride r + residue t e =
      8*(2*(t*(stride r+4)+i+e)*(r+1)+2*t+1+e) := by
    unfold width stride residue
    ring
  omega

theorem slot_guard (r t e i : ℕ) (he : e ≤ 1) : slot r t e i % 4 ≠ 2 := by
  rw [slot]
  split
  · exact (quad_guard t r e i he).2
  · have := linear_guard t r e i
    omega

theorem quad_lt (hi : i ≤ stride r) (he : e ≤ 1) :
    floorAt r t + i*(i+e) < (t+1)*width r := by
  have hh := stride_ge r
  have hd := Nat.mul_le_mul hi (show i+e ≤ stride r+1 by omega)
  unfold floorAt width
  nlinarith

theorem quad_sep (htu : t < u) (hi : i ≤ stride r) (he : e ≤ 1) (j d : ℕ) :
    floorAt r t + i*(i+e) < floorAt r u + j*(j+d) := by
  have hh : (t+1)*width r ≤ u*width r := Nat.mul_le_mul_right (width r) htu
  have hc := quad_lt (t:=t) hi he
  unfold floorAt at *
  omega

theorem linear_mod (ht : t < r) (he : e ≤ 1) (i : ℕ) :
    (t*width r + (i+e)*stride r + residue t e)%stride r = residue t e := by
  have hr : residue t e < stride r := by have := residue_bounds ht he; omega
  rw [width,← mul_assoc,← add_mul,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]

theorem slot_separate (ht : t < r) (hu : u < r) (he : e ≤ 1) (hd : d ≤ 1)
    (h : slot r t e i = slot r u d j) :
    t = u ∧ (e = d ∨ (i = 0 ∧ j = 0)) := by
  unfold slot at h
  split_ifs at h with hi hj hj
  · have htu : t = u := by
      rcases lt_trichotomy t u with h' | h' | h'
      · exact False.elim ((quad_sep h' hi he j d).ne h)
      · exact h'
      · exact False.elim ((quad_sep h' hj hd i e).ne h.symm)
    subst u
    refine ⟨rfl,?_⟩
    have heq : i*(i+e) = j*(j+d) := Nat.add_left_cancel h
    have hij : i = j := by
      rcases lt_trichotomy i j with hi' | hi' | hi'
      · nlinarith [Nat.mul_le_mul_left i he,Nat.mul_le_mul_left j hd]
      · exact hi'
      · nlinarith [Nat.mul_le_mul_left i he,Nat.mul_le_mul_left j hd]
    subst j
    rcases Nat.eq_zero_or_pos i with hz | hz
    · exact .inr ⟨hz,hz⟩
    · exact .inl (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hz heq))
  · exact False.elim ((quad_guard t r e i he).1 (h ▸ linear_guard u r d j))
  · exact False.elim ((quad_guard u r d j hd).1 (h ▸ linear_guard t r e i))
  · have hh := congrArg (fun n => n % stride r) h
    dsimp only at hh
    rw [linear_mod ht he,linear_mod hu hd] at hh
    have hu' := residue_inj t u e d he hd hh
    exact ⟨hu'.1,.inl hu'.2⟩

end ConvexPatterns
