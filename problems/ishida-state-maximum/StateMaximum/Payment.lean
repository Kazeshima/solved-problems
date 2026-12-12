import StateMaximum.Pointed
import StateMaximum.Band

/-!
The choice of g roots in the pool of h candidates pays for all
insertion costs at once. The proof uses descending factorials only.
-/

namespace StateMaximum

private theorem payment {n h M R g j : ℕ} (hm : 0 < M) (hg : g = 2*j)
    (hs : 2*g ≤ h) (hh : n ≤ M*h) (ht : (2*M*R*g)^2 ≤ n) :
    n^j * R^g ≤ h.choose g := by
  have he : n*(R*g)^2 ≤ (h+1-g)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*M)^2 by positivity)
    calc
      _ = n*(2*M*R*g)^2 := by ring
      _ ≤ n*n := Nat.mul_le_mul_left _ ht
      _ ≤ (M*h)^2 := by rw [sq]; exact Nat.mul_le_mul hh hh
      _ ≤ (M*(2*(h+1-g)))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos g)
  calc
    _ ≤ g^g * (n^j * R^g) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (n*(R*g)^2)^j := by rw [mul_pow,← pow_mul,← hg,mul_pow]; ring
    _ ≤ ((h+1-g)^2)^j := Nat.pow_le_pow_left he _
    _ = (h+1-g)^g := by rw [← pow_mul,hg]
    _ ≤ _ := h.pow_sub_le_descFactorial g
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

namespace Band
variable {n K h : ℕ} (B : Band n K)
include B

theorem root_payment (hh : n ≤ width K*h) :
    n^(8*(K+2)) * (width K ^ batch K * 2^(11*(batch K*2^K))) ≤ h.choose (batch K) := by
  have hv := payment (width_pos K) (j := 8*(K+2))
    (show batch K = 2*(8*(K+2)) by unfold batch; omega) (B.h_batch hh) hh B.generous
  rw [mul_pow,← pow_mul,show 11*2^K*batch K = 11*(batch K*2^K) by ring] at hv
  exact hv

theorem blocks_payment (hh : n ≤ width K*h) :
    n^K * K * (n * n^K) * (n+1) * (width K ^ batch K * 2^(11*(batch K*2^K))) ≤
      h.choose (batch K) := by
  apply le_trans _ (B.root_payment hh)
  apply Nat.mul_le_mul_right
  have hn := B.n_big
  have hk : K ≤ n := by have := B.batch_small; unfold batch at *; omega
  calc
    _ ≤ n^K * n * (n*n^K) * n^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) (by nlinarith)
    _ = n^(K+1+1+K+2) := by simp only [pow_add,pow_one]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Band
end StateMaximum
