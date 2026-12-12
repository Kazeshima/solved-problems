import StateMaximum.Pointed
import StateMaximum.Band

/-! Small occupancies are bounded by moving upward in V. -/

namespace StateMaximum.Band
variable {n K h : ℕ} (B : Band n K)
include B

private theorem room (hs : width K*h < n) {i : ℕ} (hi : i ≤ K+2) :
    h+i+1 ≤ n-(h+i) ∧ (1024*2^K)*(h+i) ≤ n-(h+i) := by
  have he : width K * (h+i) ≤ n+n := by
    rw [mul_add]
    exact Nat.add_le_add hs.le ((Nat.mul_le_mul_left _ hi).trans B.increment_room)
  have hp : h+i ≤ 2^K*(h+i) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  rw [width,mul_assoc] at he
  rw [mul_assoc (1024:ℕ)]
  have := B.n_big
  omega

theorem peak_large (hp : 0 < point n h)
    (hi : ∀ i ≤ n, point n i ≤ point n h) : n ≤ width K*h := by
  by_contra hn
  have hh : 0 < h := by
    by_contra he
    have hu := B.n_big
    rw [show h = 0 by omega,point,tsub_zero,zero_pow (by omega : n ≠ 0),mul_zero] at hp
    omega
  have hs := B.room (lt_of_not_ge hn) (i := 0) (by omega)
  simp only [add_zero] at hs
  have hu := point_rises hh hs.1 hs.2 B.n_square
  have hv := hi (h+1) (by omega)
  have hl := Nat.mul_lt_mul_of_pos_right (show 1 < n by have := B.n_big; omega) hp
  omega

theorem small_upper (hs : width K*h < n) :
    n^K * (n.choose h * (h+1)^(n-h)) ≤ n * pointed n := by
  have inc : ∀ i ≤ K, n^i * point n (h+1) ≤ point n (h+(i+1)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hr := B.room hs (i := i+1) (by omega)
      have ht := point_rises (by omega : 0 < h+(i+1)) hr.1 hr.2 B.n_square
      rw [pow_succ',mul_assoc,show h+(i+1+1) = h+(i+1)+1 by omega]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans ht
  have he := B.room hs (i := 0) (by omega)
  simp only [add_zero] at he
  have hc : n.choose h * (h+1)^(n-h) ≤ n * point n (h+1) := by
    calc
      _ ≤ n.choose (h+1) * (h+1)^(n-h) :=
        Nat.mul_le_mul_right _ (choose_rises he.1)
      _ = (h+1) * point n (h+1) := by
        rw [point,show n-h = n-(h+1)+1 by omega,pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hh := B.room hs (i := K+1) (by omega)
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ ((inc K le_rfl).trans (point_le (by omega)))

end StateMaximum.Band
