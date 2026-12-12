import ConvexGrowth.Residues

/-! No repeated positions across valley paths, except the shared
bottom which is used once when joining the two arms. -/
namespace ConvexGrowth

variable {D off i i' e e' j j' r : ℕ}

theorem quad_order (he : e ≤ 1) (hj : j < j') (e' : ℕ) :
    quad e j < quad e' j' := by
  have hh := Nat.mul_le_mul (show j+1 ≤ j' by omega) (show j+1 ≤ j'+e' by omega)
  unfold quad
  nlinarith [Nat.mul_le_mul_left j he]

theorem quad_collision (he : e ≤ 1) (he' : e' ≤ 1)
    (hh : quad e j = quad e' j') : j=j' ∧ (e=e' ∨ j=0) := by
  have hj : j=j' := by
    rcases lt_trichotomy j j' with h|h|h
    · exact False.elim ((quad_order he h e').ne hh)
    · exact h
    · exact False.elim ((quad_order he' h e).ne hh.symm)
  subst j'
  refine ⟨rfl,or_iff_not_imp_right.mpr ?_⟩
  intro hn
  unfold quad at hh
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < j) (Nat.add_left_cancel hh))

theorem quad_fit (hD : 4 ≤ D) (he : e ≤ 1) (hj : j ≤ D) :
    quad e j < pitch D := by
  have := Nat.mul_le_mul hj (Nat.add_le_add hj he)
  unfold quad pitch
  nlinarith

theorem row_inj {a b : ℕ} (ha : a < pitch D) (hb : b < pitch D)
    (hh : i*pitch D+a = i'*pitch D+b) : i=i' ∧ a=b := by
  have h : i=i' := by
    rcases lt_trichotomy i i' with h|h|h
    · have h₁ := Nat.mul_le_mul_right (pitch D) (show i+1 ≤ i' by omega)
      rw [Nat.succ_mul] at h₁
      omega
    · exact h
    · have h₁ := Nat.mul_le_mul_right (pitch D) (show i'+1 ≤ i by omega)
      rw [Nat.succ_mul] at h₁
      omega
  subst i'
  exact ⟨rfl,Nat.add_left_cancel hh⟩

theorem valley_collision (hD : D%8=0) (ho : off%8=0) (hc : off+16*r+16 ≤ D)
    (hi : i < r) (hi' : i' < r) (he : e ≤ 1) (he' : e' ≤ 1)
    (hh : valley D off i e j = valley D off i' e' j') :
    i=i' ∧ j=j' ∧ (e=e' ∨ j=0) := by
  have hs := congrArg (fun x => x%8) hh
  change valley D off i e j % 8 = valley D off i' e' j' % 8 at hs
  rw [valley_mod hD ho,valley_mod hD ho] at hs
  split_ifs at hs with hj hj' hj'
  · simp only [valley,arm,if_pos hj,if_pos hj'] at hh
    obtain ⟨h₁,h₂⟩ := row_inj (quad_fit (by omega) he hj) (quad_fit (by omega) he' hj') hh
    exact ⟨h₁,quad_collision he he' h₂⟩
  · exact False.elim ((quad_mod he j).1 hs)
  · exact False.elim ((quad_mod he' j').1 hs.symm)
  · have hl := congrArg (fun x => x%D) hh
    change valley D off i e j % D = valley D off i' e' j' % D at hl
    have hu := Nat.lt_of_not_ge hj
    have hu' := Nat.lt_of_not_ge hj'
    rw [linear_mod hu hc hi he,linear_mod hu' hc hi' he'] at hl
    unfold residue at hl
    have h₁ : i=i' := by omega
    have h₂ : e=e' := by omega
    subst i' e'
    rw [linear_position hu,linear_position hu'] at hh
    have h₃ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) (Nat.add_right_cancel hh)
    exact ⟨rfl,by omega,.inl rfl⟩

end ConvexGrowth
