import StateMaximum.CompressedBand
import StateMaximum.Comparison
import StateMaximum.Small

/-!
Comparison of the sum of all occupancy layers with V.
For large layers the main contribution is charged to index h-K
and the exceptional contribution to index h.
-/

open Finset StableMatching
open scoped Classical
noncomputable section

namespace StateMaximum.Band
variable {n K h : ℕ} (B : Band n K)
include B

private theorem scale_cost {a t : ℕ} (hh : n ≤ width K*h)
    (ht : t ≤ n + width K*h) (ha : h ≤ 2*a) :
    (a+1)^t ≤ n^256 * a^t := by
  have hp : 0 < a := by have := B.h_index hh; omega
  have hc : t*1 ≤ 4*width K*a := by
    have hu := Nat.mul_le_mul_left (width K) ha
    linarith
  refine (power_change hp hc).trans (Nat.mul_le_mul_right _ ?_)
  refine le_trans ?_ (Nat.pow_le_pow_left B.lo 256)
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul,width]
  exact le_of_eq (congrArg (fun x : ℕ => 2^x) (by ring))

private theorem shift_cost (hs : h ≤ n) (hh : n ≤ width K*h) :
    n^K * (n.choose h * (h-K)^(n-h)) ≤ n * pointed n := by
  have hi := B.h_index hh
  have hu : n ≤ 2 * width K * (h-K) := by
    refine hh.trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have he := point_shift (k := K) (by omega : 0 < h-K) (by omega : h-K+K ≤ n) hu
  rw [Nat.sub_add_cancel (by omega : K ≤ h)] at he
  exact he.trans (Nat.mul_le_mul B.width_power (point_le (by omega)))

private theorem large_upper (I : Market n) (hs : h ≤ n) (hh : n ≤ width K*h) :
    n^K * (I.occupancy h).card ≤ n^256 * (n+1) * pointed n := by
  let A := (h-K)^(n+width K*h)
  let E := (I.excessSets h K (cutoff h)).card
  have hi := B.h_index hh
  have hp : 0 < A := Nat.pow_pos (by omega : 0 < h-K)
  have he := I.compressed_layer (cutoff h) (by omega : K ≤ h) (cutoff_sum h K)
  have hu := B.scale_cost (a := h-K) hh le_rfl (by omega)
  have hv := B.scale_cost (a := h) (t := n-h) hh (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = n^K * (A * (I.occupancy h).card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ he
    _ = (n^K * (n.choose h * (h-K)^(n-h))) * (h-K+1)^(n+width K*h) +
        (n^K * E) * (A*(h+1)^(n-h)) := by
      rw [mul_add]
      exact congrArg₂ (·+·) (by ac_rfl) (by dsimp [E,A]; ac_rfl)
    _ ≤ (n * pointed n) * (n^256 * A) + n.choose h * (A * (n^256 * h^(n-h))) :=
      Nat.add_le_add (Nat.mul_le_mul (B.shift_cost hs hh) hu)
        (Nat.mul_le_mul (B.few I hh) (Nat.mul_le_mul_left _ hv))
    _ = A * (n^256 * n * pointed n) + A * (n^256 * point n h) :=
      congrArg₂ (·+·) (by ac_rfl) (by unfold point; ac_rfl)
    _ ≤ A * (n^256 * n * pointed n) + A * (n^256 * pointed n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (point_le hs))) _
    _ = _ := by rw [mul_add (n^256) n, mul_one, add_mul, mul_add]

theorem layer_upper (I : Market n) (hs : h ≤ n) :
    n^K * (I.occupancy h).card ≤ n^258 * pointed n := by
  have hn := B.n_big
  by_cases hh : n ≤ width K*h
  · refine (B.large_upper I hs hh).trans (Nat.mul_le_mul_right _ ?_)
    rw [show n^258 = n^256 * n^2 by rw [← pow_add]]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · refine ((Nat.mul_le_mul_left _ (I.occupancy_upper h)).trans
      (B.small_upper (lt_of_not_ge hh))).trans (Nat.mul_le_mul_right _ ?_)
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 258)

theorem upper (I : Market n) : n^K * I.states.card ≤ n^260 * pointed n := by
  have hn := B.n_big
  rw [I.occupancy_sum,mul_sum]
  calc
    _ ≤ ∑ _h ∈ range (n+1), n^258 * pointed n :=
      sum_le_sum fun h hh => B.layer_upper I (Nat.le_of_lt_succ (mem_range.mp hh))
    _ = (n+1)*n^258 * pointed n := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_assoc]
    _ ≤ n^2*n^258 * pointed n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
    _ = _ := by rw [← pow_add]

end StateMaximum.Band
