import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The comparison sum V counts idempotent maps. Two adjacent terms
control occupancy near zero and locate a maximizing index without
using any asymptotic approximation to a factorial.
-/

open Finset
noncomputable section

namespace StateMaximum

def point (n h : ℕ) := n.choose h * h^(n-h)
def pointed (n : ℕ) := ∑ h ∈ range (n+1), point n h

theorem point_le {n h : ℕ} (hh : h ≤ n) : point n h ≤ pointed n :=
  single_le_sum (f := point n) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

theorem choose_down (n a k : ℕ) :
    a^k * n.choose (a+k) ≤ n^k * n.choose a := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = a^k * (n.choose (a+k+1) * a) := by rw [pow_succ]; ring
      _ ≤ a^k * (n.choose (a+k+1) * (a+k+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = a^k * (n.choose (a+k) * (n-(a+k))) := by rw [Nat.choose_succ_right_eq]
      _ ≤ a^k * (n.choose (a+k) * n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = a^k * n.choose (a+k) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

private theorem bernoulli_step (r t : ℕ) : (r+t) * r^t ≤ r * (r+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = (r+t) * r^t * r + r^t*r := by ring
      _ ≤ r * (r+1)^t * r + (r+1)^t*r := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by ring

theorem power_stride {r t k : ℕ} (hr : 0 < r) (ht : k*r ≤ t) :
    2^k * r^t ≤ (r+1)^t := by
  have he : 2*r^r ≤ (r+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [show r*(2*r^r) = (r+r)*r^r by ring]
    exact bernoulli_step _ _
  have hs : k*r + (t-k*r) = t := Nat.add_sub_of_le ht
  calc
    _ = (2*r^r)^k * r^(t-k*r) := by
      rw [mul_pow,← pow_mul,mul_assoc,← pow_add,mul_comm r k,hs]
    _ ≤ ((r+1)^r)^k * (r+1)^(t-k*r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he _) (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = _ := by rw [← pow_mul,← pow_add,mul_comm r k,hs]

theorem choose_rises {n h : ℕ} (hh : h+1 ≤ n-h) : n.choose h ≤ n.choose (h+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ hh

theorem point_rises {n h k : ℕ} (hh : 0 < h) (hl : h+1 ≤ n-h)
    (ht : k*h ≤ n-h) (hk : n*n ≤ 2^k) : n * point n h ≤ point n (h+1) := by
  have he : (h+1) * point n (h+1) = n.choose (h+1) * (h+1)^(n-h) := by
    unfold point
    conv_rhs => rw [show n-h = n-(h+1)+1 by omega,pow_succ]
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h+1 by omega)
  rw [he,point]
  calc
    _ = n.choose h * ((n * (h+1)) * h^(n-h)) := by ring
    _ ≤ n.choose (h+1) * (2^k * h^(n-h)) :=
      Nat.mul_le_mul (choose_rises hl) (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left n (by omega : h+1 ≤ n)).trans hk))
    _ ≤ _ := Nat.mul_le_mul_left _ (power_stride hh ht)

theorem pointed_max (n : ℕ) : ∃ h ≤ n, 0 < point n h ∧
    (∀ i ≤ n, point n i ≤ point n h) ∧ pointed n ≤ (n+1) * point n h := by
  have hp : (range (n+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨h,hh,hm⟩ := exists_max_image _ (point n) hp
  have hi : ∀ i ≤ n, point n i ≤ point n h :=
    fun i hi => hm i (mem_range.mpr (by omega))
  refine ⟨h,Nat.le_of_lt_succ (mem_range.mp hh),?_,hi,?_⟩
  · exact lt_of_lt_of_le (by simp [point]) (hi n le_rfl)
  · calc
      _ ≤ ∑ _i ∈ range (n+1), point n h := sum_le_sum hm
      _ = _ := by simp

end StateMaximum
