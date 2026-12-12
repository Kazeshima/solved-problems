import ConvexPatterns.Decode
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Sum

/-! A square-root window and an elementary binomial estimate. -/
namespace ConvexPatterns
open LocalConvex

variable {k n m c : ℕ}

theorem room_le (hk : k ≥ 1) (hn : m+c+1+m = n) :
    room k m (m+1) c ≤ (k+1)*n := by
  rw [← hn]
  unfold room budget
  nlinarith

theorem weighted_choose (hk : k ≥ 1) (hc : c ≤ n) :
    ((k+1)*n).choose c * k^(k*n) ≤ (k+1)^((k+1)*n) := by
  let r := (k+1)*n
  have hh : k*n ≤ r-c := by unfold r; rw [Nat.add_mul,one_mul]; omega
  have hi : c ∈ Finset.range (r+1) := by
    unfold r
    rw [Finset.mem_range,Nat.add_mul,one_mul]
    omega
  have hs := Finset.single_le_sum (f:=fun i => (1:ℕ)^i * k^(r-i) * r.choose i)
    (fun _ _ => Nat.zero_le _) hi
  change r.choose c * k^(k*n) ≤ (k+1)^r
  rw [Nat.add_comm k 1,add_pow]
  simpa only [one_pow,one_mul,Nat.cast_id] using
    le_trans (show r.choose c * k^(k*n) ≤ 1^c * k^(r-c) * r.choose c by
      rw [one_pow,one_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk hh)) hs

theorem central_bound (hk : k ≥ 1) (hn : n ≥ 9) :
    LocalConvex.count k n * (k^k)^n ≤ n^(2*n.sqrt+1) * ((k+1)^(k+1))^n := by
  have hs := Nat.sqrt_le n
  have hl : 3 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  obtain ⟨c,hc⟩ : ∃ c, n.sqrt+c+1+n.sqrt=n :=
    ⟨n-(2*n.sqrt+1),by
      have : 2*n.sqrt+1 ≤ n := by nlinarith
      omega⟩
  have hb : n ≤ (n.sqrt+1)*(n.sqrt+1) := (Nat.lt_succ_sqrt n).le
  have hu := count_bound k hc hb
  have hi := Nat.choose_le_choose c (room_le hk hc)
  rw [← pow_mul,← pow_mul]
  refine le_trans (Nat.mul_le_mul_right _ hu) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ hi)
    (weighted_choose hk (by omega)))

end ConvexPatterns
