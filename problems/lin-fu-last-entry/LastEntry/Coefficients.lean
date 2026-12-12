import LastEntry.Accumulated
import Mathlib.Algebra.Polynomial.Roots

/-! Extract each of the three marked counts by polynomial uniqueness. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset Polynomial

def coded (s : Finset Word) (d : Word → ℕ) (w : Word → ℤ) :=
  ∑ v ∈ s, C (w v) * X ^ d v

theorem encoded (s : Finset Word) (d : Word → ℕ) (w : Word → ℤ) (x : ℤ) :
    (coded s d w).eval x = ∑ v ∈ s, w v * x ^ d v := by
  simp only [coded,eval_finset_sum,eval_mul_X_pow,eval_C]

theorem decoded (s : Finset Word) (d : Word → ℕ) (w : Word → ℤ) (i : ℕ) :
    (coded s d w).coeff i = ∑ v ∈ s.filter (fun v => d v = i), w v := by
  rw [sum_filter,coded]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [sum_insert hv,sum_insert hv,coeff_add,coeff_C_mul_X_pow,ih]
    by_cases h : i = d v <;> simp only [h,eq_comm,if_true,if_false]

theorem extract (s t : Finset Word) (d e : Word → ℕ) (w v : Word → ℤ)
    (h : ∀ x : ℤ, ∑ a ∈ s, w a * x ^ d a = ∑ a ∈ t, v a * x ^ e a) (i : ℕ) :
    ∑ a ∈ s.filter (fun a => d a = i), w a =
      ∑ a ∈ t.filter (fun a => e a = i), v a := by
  have he : coded s d w = coded t e v := by
    apply Polynomial.funext
    intro x; rw [encoded,encoded,h]
  rw [← decoded,← decoded,he]

theorem fixed_right (n m j : ℕ) (z y : ℤ) :
    (∑ w ∈ ((perms (n+1)).filter (fun w => permLast (n+1) w = m)).filter
        (fun w => rmax w = j), z ^ lmin w * y ^ asc w) =
    (∑ e ∈ ((inversions (n+1)).filter (fun e => invLast e = m)).filter
        (fun e => rmin e = j), z ^ maxCount 0 e * y ^ rep e) :=
  extract _ _ rmax rmin (fun w => z ^ lmin w * y ^ asc w)
    (fun e => z ^ maxCount 0 e * y ^ rep e) (fun b => fixed_mass b z y n m) j

theorem fixed_ascent (n m j i : ℕ) (z : ℤ) :
    (∑ w ∈ (((perms (n+1)).filter (fun w => permLast (n+1) w = m)).filter
        (fun w => rmax w = j)).filter (fun w => asc w = i), z ^ lmin w) =
    (∑ e ∈ (((inversions (n+1)).filter (fun e => invLast e = m)).filter
        (fun e => rmin e = j)).filter (fun e => rep e = i), z ^ maxCount 0 e) :=
  extract _ _ asc rep (fun w => z ^ lmin w)
    (fun e => z ^ maxCount 0 e) (fixed_right n m j z) i

theorem four_counts (n m j i l : ℕ) :
    ((perms (n+1)).filter (fun w =>
        (permLast (n+1) w,rmax w,lmin w,asc w) = (m,j,l,i))).card =
    ((inversions (n+1)).filter (fun e =>
        (invLast e,rmin e,maxCount 0 e,rep e) = (m,j,l,i))).card := by
  have hh := extract
    ((((perms (n+1)).filter (fun w => permLast (n+1) w = m)).filter
      (fun w => rmax w = j)).filter (fun w => asc w = i))
    ((((inversions (n+1)).filter (fun e => invLast e = m)).filter
      (fun e => rmin e = j)).filter (fun e => rep e = i))
    lmin (maxCount 0) (fun _ => 1) (fun _ => 1)
    (fun z => by simpa only [one_mul] using fixed_ascent n m j i z) l
  simpa only [sum_const,nsmul_eq_mul,mul_one,Int.ofNat_inj,filter_filter,
    Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using hh

theorem two_counts (n m j : ℕ) :
    ((perms (n+1)).filter (fun w => (permLast (n+1) w,rmax w) = (m,j))).card =
    ((inversions (n+1)).filter (fun e => (invLast e,rmin e) = (m,j))).card := by
  simpa only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,Int.ofNat_inj,
    filter_filter,Prod.mk.injEq] using fixed_right n m j 1 1

end LastEntry
