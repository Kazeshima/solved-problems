import Finch.Mass
import Finch.Tail
import Mathlib.Tactic.Linarith

namespace Finch

/-- The entire count sequence depends only on the degree. -/
theorem Lattice.digital {G : Type} [AddCommGroup G] (L : Lattice G)
    {q n : ℕ} (hq : L.dirs.ncard = q+1) (hn : 0 < n) :
    (q+1)*mass q n = q*L.count n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hw : n = 1
    · simp [hw]
    have h := ih (n/2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2*(n/2) by omega,mass_even,L.count_even (by omega),hq,h]
      ring
    · have h' := ih (n/2+1) (by omega) (by omega)
      have hh := L.count_odd (n := n/2) (by omega)
      rw [hq] at hh
      rw [show n = 2*(n/2)+1 by omega,mass_odd]
      nlinarith only [congrArg (q*·) h,h',congrArg (q*·) hh]

theorem A_mass : A = mass 3 := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have he := square.digital (q := 3) square_degree hn
  have hh := profile hn
  unfold U at hh
  omega

theorem weight_formula (n : ℕ) : weight n = 3^ones n := by
  unfold weight
  rw [A_mass,mass_succ,Nat.add_sub_cancel_left]

theorem tail_reversed (r t : ℕ) (ht : t < 2^r) :
    tail A r (t+1) = tail A r t + 3^ones (2^r-t-1) := by
  have he := A_succ (2^r-t-1)
  rw [weight_formula,show 2^r-t-1+1 = 2^r-t by omega] at he
  have hh := A_mono (Nat.sub_le (2^r) t)
  unfold tail
  rw [←Nat.sub_sub]
  have := Nat.zero_le (3^ones (2^r-t-1))
  omega

end Finch
