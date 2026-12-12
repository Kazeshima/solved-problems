import ConvexGrowth.Residues

/-! Arithmetic progressions that use the missing ranks across copies. -/
namespace ConvexGrowth

def wire (m t e i : ℕ) := t + (2*i+e)*m

variable {m t t' e e' i i' b n D C j P y z x d : ℕ}

theorem wire_cover (ha : i < 2*b) (m t : ℕ) :
    ∃ a < b, ∃ e ≤ 1, wire m t e a = t+i*m := by
  refine ⟨i/2,by omega,i%2,by omega,?_⟩
  rw [wire,Nat.div_add_mod]

theorem wire_unique (ht : t < m) (ht' : t' < m) (he : e ≤ 1) (he' : e' ≤ 1)
    (hh : wire m t e i = wire m t' e' i') : t=t' ∧ e=e' ∧ i=i' := by
  have hm := congrArg (fun x => x%m) hh
  simp only [wire,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt ht'] at hm
  subst t'
  have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (Nat.add_left_cancel hh)
  omega

theorem wire_step (m t e i : ℕ) : wire m t e (i+1) = wire m t e i + 2*m := by
  unfold wire
  ring

theorem wire_first (ht : t < m) (he : e ≤ 1) : wire m t e 0 < 2*m := by
  have := Nat.mul_le_mul_right m he
  simp only [wire,Nat.mul_zero,Nat.zero_add]
  omega

theorem wire_last (ht : t < m) (he : e ≤ 1) (hi : i+1=b) :
    wire m t e i < 2*b*m ∧ 2*b*m ≤ wire m t e i+2*m := by
  have := Nat.mul_le_mul_right m he
  subst b
  unfold wire
  constructor <;> nlinarith

theorem wire_meets_arm (hc : 8*(m+1) ≤ C) (hD : C+16 ≤ D) (ht : t < 2*m)
    (P : ℕ) :
    P+C+2*m ≤ (P+D+2*m)+t ∧ (P+D+2*m)+t ≤ P+C+D := by omega

theorem last_accepts (hy : y+d ≤ z) (hz : n ≤ z+d) (hx : x < n) :
    y+x ≤ 2*z+3 := by omega

theorem spare_accepts (hc : 8*(m+1) ≤ C) (hD : C+16 ≤ D) (P : ℕ) :
    P+C < P+D+2*m-1 ∧ P+D+2*m-1 ≤ P+C+D := by omega

theorem filler_gap (hu : ∀ t, x < t → t < y → t%4 ≠ 2) :
    y ≤ x+4 := by
  by_contra hn
  have h₁ := hu (x+1) (by omega) (by omega)
  have h₂ := hu (x+2) (by omega) (by omega)
  have h₃ := hu (x+3) (by omega) (by omega)
  have h₄ := hu (x+4) (by omega) (by omega)
  omega

theorem filler_bend (h : y < x) (hu : ∀ t, x < t → t < z → t%4 ≠ 2) :
    y+z ≤ 2*x+3 := by
  by_cases hh : x < z
  · have := filler_gap hu
    omega
  omega

end ConvexGrowth
