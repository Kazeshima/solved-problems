import Fracton.Endpoint
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Diagonalization of the four-dimensional chain recursion. Index n means n+1 vertices. -/

noncomputable section
namespace Fracton

def chain : ℕ → Profile
  | 0 => ⟨2,1,2,0⟩
  | n+1 => (chain n).step

def α : ℝ := 1 + Real.sqrt 5
def β : ℝ := 1 - Real.sqrt 5

theorem α_equation : α ^ 2 = 2*α+4 := by
  unfold α
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem β_equation : β ^ 2 = 2*β+4 := by
  unfold β
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

def mode (t : ℝ) (z : Profile) : ℝ := 2*z.F + (t-4)*z.R

theorem chain_mode {t : ℝ} (ht : t^2 = 2*t+4) (n : ℕ) :
    mode t (chain n) = t^(n+1) := by
  induction n with
  | zero => norm_num [mode,chain]
  | succ n ih =>
    rw [chain,pow_succ _ (n+1), ← ih]
    unfold mode Profile.step
    dsimp only
    push_cast
    linear_combination -(chain n).R * ht

def twice (z : Profile) : ℝ := 2*((z.J : ℝ)-z.R-z.T)
def parity (z : Profile) : ℝ := 3*(z.F : ℝ)-10*z.R+z.J+2*z.T

theorem chain_twice (n : ℕ) : twice (chain n) = 2^(n+1) := by
  induction n with
  | zero => norm_num [twice,chain]
  | succ n ih =>
    rw [chain,pow_succ _ (n+1), ← ih]
    unfold twice Profile.step
    dsimp only
    push_cast
    ring

theorem chain_parity (n : ℕ) : parity (chain n) = 2*(-1)^(n+1) := by
  induction n with
  | zero => norm_num [parity,chain]
  | succ n ih =>
    rw [chain,pow_succ _ (n+1), ← mul_assoc, ← ih]
    unfold parity Profile.step
    dsimp only
    push_cast
    ring

def periodic (L : ℕ) : ℝ := α^L + β^L + (2^L - 4*(-1)^L)/3

theorem periodic_count (n : ℕ) : ((chain n).close : ℝ) = periodic (n+1) := by
  unfold periodic
  rw [← chain_mode α_equation, ← chain_mode β_equation, ← chain_twice,
    show (4 : ℝ)*(-1)^(n+1) = 2*parity (chain n) by rw [chain_parity]; ring]
  unfold Profile.close mode twice parity α β
  push_cast
  ring

end Fracton
