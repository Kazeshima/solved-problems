import Mathlib.Algebra.Ring.Aut
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The 2-primary order of the fifth-power action, by direct arithmetic. -/

namespace PauliPeriod

theorem aut_mul (σ τ : RingAut ℂ) (z : ℂ) : (σ*τ) z = σ (τ z) := rfl
theorem aut_one (z : ℂ) : (1 : RingAut ℂ) z = z := rfl

theorem aut_iter (σ : RingAut ℂ) (t : ℕ) (z : ℂ) : (σ^t) z = σ^[t] z := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ',aut_mul,ih,Function.iterate_succ_apply']

theorem fifth_iter {σ : RingAut ℂ} {z : ℂ} (e : σ z = z^5) (t : ℕ) :
    σ^[t] z = z^(5^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih,map_pow,e,← pow_mul,pow_succ' 5]

theorem five_dyadic (t : ℕ) :
    ∃ a : ℕ, Odd a ∧ 5^(2^t) = 2^(t+2)*a+1 := by
  induction t with
  | zero => exact ⟨1,odd_one,rfl⟩
  | succ t ih =>
    obtain ⟨a,h,e⟩ := ih
    refine ⟨a*(2*(2^t*a)+1), h.mul ⟨_,rfl⟩, ?_⟩
    rw [pow_succ 2 t,pow_mul,e]
    ring

theorem fifth_period {σ : RingAut ℂ} {z : ℂ} {r : ℕ} (e : σ z = z^5)
    (h : z^(2^r) = 1) : Function.IsPeriodicPt σ (2^r) z := by
  obtain ⟨a,_,t⟩ := five_dyadic r
  change σ^[2^r] z = z
  rw [fifth_iter e,t,pow_succ, pow_mul,pow_add,pow_mul,h,one_pow,one_pow,one_mul]

theorem odd_fixed {f : ℂ → ℂ} {z : ℂ} {r m : ℕ} (h : Function.IsPeriodicPt f m z)
    (t : Function.IsPeriodicPt f (2^r) z) (l : Odd m) : f z = z := by
  have e := h.gcd t
  rw [((Nat.coprime_two_right.mpr l).pow_right _).gcd_eq_one] at e
  exact e

theorem fifth_bound {σ : RingAut ℂ} {z : ℂ} {r t u : ℕ}
    (e : σ z = z^5) (h : z^(2^r) = 1) (v : Odd u)
    (p : Function.IsPeriodicPt σ (2^t*u) z) : z^(2^(t+2)) = 1 := by
  have y : Function.IsPeriodicPt (σ^[2^t]) u z := by
    change (σ^[2^t])^[u] z = z
    rw [← Function.iterate_mul]
    exact p
  have f := odd_fixed y ((fifth_period e h).iterate _) v
  obtain ⟨a,ha,w⟩ := five_dyadic t
  rw [fifth_iter e,w,pow_succ,pow_mul] at f
  have nz : z ≠ 0 := by
    intro g
    rw [g, zero_pow (by positivity)] at h
    exact zero_ne_one h
  have b : (z^(2^(t+2)))^a = 1 := mul_right_cancel₀ nz (f.trans (one_mul _).symm)
  have c : (z^(2^(t+2)))^(2^r) = 1 := by rw [pow_right_comm,h,one_pow]
  have d := pow_gcd_eq_one _ b c
  rw [((Nat.coprime_two_right.mpr ha).pow_right _).gcd_eq_one,pow_one] at d
  exact d

theorem odd_expand {n t : ℕ} (p : 0 < t) (u : t ≤ 2^n) :
    ∃ a : ℕ, Odd a ∧ t ∣ 2^n*a := by
  obtain ⟨k,a,ha,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ ha.pos).trans u)
  exact ⟨a,ha,mul_dvd_mul (pow_dvd_pow _ e) (dvd_refl _)⟩

end PauliPeriod
