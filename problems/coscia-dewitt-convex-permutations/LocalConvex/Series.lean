import LocalConvex.Recurrence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generating series on the initial interval of convergence. -/
namespace LocalConvex
noncomputable section
open List Cap Filter Topology
open scoped Classical

variable {k n : ℕ} {t u v : Cap} {q : ℝ}

/-- The analytic germ at the origin specified by the counting problem. -/
def F (k : ℕ) (q : ℝ) : ℝ := ∑' n : ℕ, (count k n : ℝ) * q^n

def T (k : ℕ) (t u v : Cap) (q : ℝ) : ℝ :=
  1 + q * ∑' n : ℕ, (cards k (n+1) t u v : ℝ) * q^n

theorem cards_le (hk : k ≤ 2) (n : ℕ) (t u v : Cap) :
    cards k (n+1) t u v ≤ 2^n := by
  induction n generalizing t u v with
  | zero =>
    by_cases h : t.pass 1
    · rw [cards_start k t u v h]; simp
    · have he : t = bound 0 := by cases t <;> simp [pass] at h ⊢; omega
      rw [he,cards_zero]
      exact Nat.zero_le _
  | succ n ih =>
    by_cases h : t.pass 1
    · rw [cards_step hk n u v h,pow_succ,mul_two]
      exact Nat.add_le_add (ih _ _ _) (ih _ _ _)
    · have he : t = bound 0 := by cases t <;> simp [pass] at h ⊢; omega
      rw [he,cards_zero]
      exact Nat.zero_le _

theorem cards_bound (hk : k ≤ 2) (hq : 0 ≤ q) (n : ℕ) (t u v : Cap) :
    ‖(cards k (n+1) t u v : ℝ) * q^n‖ ≤ (2*q)^n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)),mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cards_le hk n t u v) (pow_nonneg hq _)

theorem cards_sum (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) (t u v : Cap) :
    Summable fun n : ℕ => (cards k (n+1) t u v : ℝ) * q^n :=
  (summable_geometric_of_lt_one (by linarith : 0 ≤ 2*q) h).of_norm_bounded _
    (fun n => cards_bound hk hq n t u v)

@[simp] theorem T_zero (k : ℕ) (u v : Cap) (q : ℝ) : T k (bound 0) u v q = 1 := by
  simp [T,cards_zero]

theorem T_step (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) (u v : Cap) (ht : t.pass 1) :
    T k t u v q =
      1-q + q*T k t.down (bound k) v.up q + q*T k u v (bound (k+1)) q := by
  let L (n : ℕ) : ℝ := (cards k (n+1) t.down (bound k) v.up : ℝ) * q^n
  let R (n : ℕ) : ℝ := (cards k (n+1) u v (bound (k+1)) : ℝ) * q^n
  have hL : Summable L := cards_sum hk hq h _ _ _
  have hR : Summable R := cards_sum hk hq h _ _ _
  have shift : (fun n : ℕ => (cards k (n+2) t u v : ℝ) * q^(n+1)) =
      fun n => (L n + R n)*q := by
    funext n
    rw [cards_step hk n u v ht,Nat.cast_add,pow_succ]
    unfold L R
    ring
  unfold T
  rw [(cards_sum hk hq h t u v).tsum_eq_zero_add, cards_start _ _ _ _ ht,
      shift,tsum_mul_right,hL.tsum_add hR]
  change 1 + q * ((↑(1 : ℕ) : ℝ) * q^0 + ((∑' n, L n) + ∑' n, R n)*q) =
    1-q + q*(1+q*∑' n, L n) + q*(1+q*∑' n, R n)
  simp only [Nat.cast_one]
  ring

end
end LocalConvex
