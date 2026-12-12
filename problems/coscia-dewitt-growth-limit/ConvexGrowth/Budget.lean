import ConvexGrowth.Entropy

/-! One sparse positional set and a separate auxiliary bit string.
The constants do not depend on n. -/
namespace ConvexGrowth

def precisionScale (C r : ℕ) := (2*(2*(2*r)*C+1))*(2*(2*r))*C

theorem record_budget {R C r n M d b N : ℕ}
    (hC : 0 < C) (hM : precisionScale C r ≤ M)
    (hN : N ≤ C*n) (hd : M*d ≤ C*n) (hb : b*(2*r) ≤ n)
    (hR : R ≤ N.choose d * 2^b) : R^r ≤ 2^n := by
  let q := 2*(2*(2*r)*C+1)
  have hh : q*(2*(2*r))*d ≤ n := by
    apply le_of_mul_le_mul_left _ hC
    rw [show C*(q*(2*(2*r))*d) = precisionScale C r*d by
      unfold precisionScale q
      ring]
    exact (Nat.mul_le_mul_right d hM).trans hd
  have hc := sparse_bytes (le_refl q) hh hN
  have hu : (2^b)^(2*r) ≤ (2:ℕ)^n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hv := Nat.pow_le_pow_left hR (2*r)
  rw [mul_pow] at hv
  apply (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm r,pow_two]
  exact hv.trans (Nat.mul_le_mul hc hu)

end ConvexGrowth
