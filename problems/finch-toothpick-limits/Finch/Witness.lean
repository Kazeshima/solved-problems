import Finch.Odd

namespace Finch

def Boundary (r t : ℕ) := t = 0 ∨ ∃ i j : ℕ, i+j ≤ r ∧ t = 3^i*2^j

theorem Boundary.grow {r s t : ℕ} (hrs : r ≤ s) (h : Boundary r t) : Boundary s t := by
  rcases h with he | ⟨i,j,hij,he⟩
  · exact .inl he
  · exact .inr ⟨i,j,hij.trans hrs,he⟩

/-- Rounding a slope down to the last comparison threshold leaves the
chosen prefix unchanged. -/
theorem round_down (a b k p u : ℕ) :
    ∃ t : ℕ, Boundary (k+u) t ∧ b*t ≤ a ∧
      ∀ x : ℕ, t ≤ x → b*x ≤ a → greedy x 1 k p (3^u) = greedy a b k p (3^u) := by
  induction k generalizing p u with
  | zero =>
    exact ⟨0,.inl rfl,by omega,fun _ _ _ => rfl⟩
  | succ k ih =>
    let v := 3*3^u*2^k
    by_cases h : a < b*v
    · obtain ⟨t,ht,hl,he⟩ := ih (2*p) u
      refine ⟨t,ht.grow (by omega),hl,?_⟩
      intro x hx hu
      have hh := Nat.lt_of_mul_lt_mul_left (hu.trans_lt h)
      simp only [greedy,one_mul,if_pos (show x < 3*3^u*2^k from hh),
        if_pos (show a < b*(3*3^u*2^k) from h)]
      exact he _ hx hu
    · obtain ⟨t,ht,hl,he⟩ := ih (2*p+1) (u+1)
      have hv : Boundary (k+1+u) v := by
        exact .inr ⟨u+1,k,by omega,by unfold v; rw [pow_succ']⟩
      refine ⟨max v t,?_,?_,?_⟩
      · rcases Nat.le_total v t with hv' | ht'
        · rw [max_eq_right hv']
          exact ht.grow (by omega)
        · rwa [max_eq_left ht']
      · rcases Nat.le_total v t with hv' | ht'
        · rwa [max_eq_right hv']
        · rw [max_eq_left ht']
          exact le_of_not_gt h
      · intro x hx hu
        have hx' : ¬ x < 3*3^u*2^k := not_lt.mpr ((le_max_left v t).trans hx)
        simp only [greedy,one_mul,if_neg hx',if_neg (show ¬ a < b*(3*3^u*2^k) from h)]
        rw [←pow_succ' 3 u]
        exact he _ ((le_max_right v t).trans hx) hu

end Finch
