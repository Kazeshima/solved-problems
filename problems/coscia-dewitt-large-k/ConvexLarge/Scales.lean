import ConvexLarge.Words

/-! Scale the odd number of slots to fill the available curvature
budget. The gap in bin size stays bounded for fixed K and C. -/
namespace ConvexLarge

def quantum (K C : ℕ) := 2*(C+2)*(K+3)
def radius (K C k : ℕ) := k/quantum K C-1

variable {K C k D : ℕ}

theorem times_pos (D C : ℕ) : 0 < times D C := Nat.succ_pos _
theorem quantum_pos (K C : ℕ) : 0 < quantum K C :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)

theorem radius_ge (hn : (D+1)*quantum K C ≤ k) : D ≤ radius K C k := by
  have hh := (Nat.le_div_iff_mul_le (quantum_pos K C)).mpr hn
  unfold radius
  omega

theorem radius_budget (hd : 0 < radius K C k) :
    times (radius K C k) C * (K+3) ≤ k := by
  have hh : k/quantum K C=radius K C k+1 := by unfold radius at *; omega
  have ht := Nat.div_mul_le_self k (quantum K C)
  rw [hh,quantum,← Nat.mul_assoc] at ht
  apply le_trans _ ht
  apply Nat.mul_le_mul_right
  unfold times
  rw [← Nat.mul_assoc]
  rw [Nat.mul_comm 2 (radius K C k)]
  simp only [Nat.add_mul,Nat.mul_two,one_mul,Nat.mul_one]
  omega

theorem radius_close (K C k : ℕ) :
    k ≤ (times (radius K C k) C + 4*(C+2))*(K+3) := by
  have hh : k/quantum K C+1 ≤ radius K C k+2 := by unfold radius; omega
  have ht := (Nat.lt_mul_div_succ k (quantum_pos K C)).le.trans
    (Nat.mul_le_mul_left _ hh)
  apply le_trans ht
  rw [Nat.mul_comm (quantum K C),quantum,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  unfold times
  rw [← Nat.mul_assoc]
  rw [Nat.mul_comm 2 (radius K C k)]
  simp only [Nat.add_mul,Nat.mul_two,one_mul,Nat.mul_one]
  omega

end ConvexLarge
