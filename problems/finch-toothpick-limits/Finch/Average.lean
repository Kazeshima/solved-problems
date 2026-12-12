import Finch.Modulus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Finch

noncomputable section

/-- Expectation at the number of successes in r independent trials of
success probability 1/3. Only this two-branch recursion is used. -/
def avg : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | r+1, f => (2*avg r f + avg r (fun i => f (i+1)))/3

theorem avg_mono (r : ℕ) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    avg r f ≤ avg r g := by
  induction r generalizing f g with
  | zero => exact h _
  | succ r ih =>
    conv_rhs => rw [avg]
    rw [avg]
    have h₁ := ih h
    have h₂ := ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) fun i => h (i+1)
    linarith

theorem avg_const (r : ℕ) (x : ℝ) : avg r (fun _ => x) = x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [avg,ih]; ring

theorem avg_affine (r : ℕ) (a b : ℝ) (f : ℕ → ℝ) :
    avg r (fun i => a+b*f i) = a+b*avg r f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    conv_rhs => rw [avg]
    rw [avg,ih,ih (fun i => f (i+1))]
    ring

theorem avg_mul (r : ℕ) (b : ℝ) (f : ℕ → ℝ) :
    avg r (fun i => b*f i) = b*avg r f := by
  simpa only [zero_add] using avg_affine r 0 b f

def spread (r : ℕ) (t : ℝ) := 2*r/9 + ((r:ℝ)/3-t)^2

theorem avg_square (r : ℕ) (t : ℝ) :
    avg r (fun i => ((i:ℝ)-t)^2) = spread r t := by
  induction r generalizing t with
  | zero => simp [avg,spread]
  | succ r ih =>
    have he : (fun i : ℕ => (((i+1:ℕ):ℝ)-t)^2) = fun i : ℕ => ((i:ℝ)-(t-1))^2 := by
      funext i
      push_cast
      ring
    rw [avg,ih,he,ih]
    unfold spread
    push_cast
    ring

theorem avg_error (r : ℕ) (u v t h : ℝ) :
    avg r (fun i => u+v*(1+((i:ℝ)-t)^2/h^2)) = u+v*(1+spread r t/h^2) := by
  rw [avg_affine]
  have he : (fun i : ℕ => 1+((i:ℝ)-t)^2/h^2) =
      fun i : ℕ => 1+(h^2)⁻¹*((i:ℝ)-t)^2 := by
    funext i
    rw [div_eq_inv_mul]
  rw [he,avg_affine,avg_square,←div_eq_inv_mul]

end
end Finch
