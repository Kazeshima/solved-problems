import Rhombus.Orbit

/-!
# The two parity components of the reflected orbit count

On either row parity, the two nonconstant parts of the sum of the diagonal
reflection counts are quadratics times geometric sequences. The two constant
terms cancel exactly. The step used here increases the row index by two.
-/

namespace Rhombus.Corona
noncomputable section

def jump (r : ℚ) (f : ℕ → ℚ) (n : ℕ) :=
  f (n+6) - 3*r*f (n+4) + 3*r^2*f (n+2) - r^3*f n

def fast (n j : ℕ) : ℚ :=
  (2:ℚ)^n / (2 * 2^((n+j)%2)) * D ((n+j)/2) j

def slow (n j : ℕ) : ℚ :=
  (2:ℚ)^((n+j)/2+j/2-j) * E ((n+j)/2) j

private theorem axis_split (n j : ℕ) (hj : j ≤ n) :
    axis n j = fast n j - slow n j + (if j%2 = 0 then 1 else 0)
      - (if (n+j)%2 = 0 then 1 else 0) := by
  have h₁ : ((2:ℚ)^((n+j)/2))^2 * 2^((n+j)%2) = 2^n*2^j := by
    rw [← pow_mul, ← pow_add, ← pow_add, show (n+j)/2*2+(n+j)%2=n+j by omega]
  have h₂ : (2:ℚ)^((n+j)/2) * 2^(j/2) = 2^((n+j)/2+j/2-j) * 2^j := by
    rw [← pow_add, ← pow_add, show (n+j)/2+j/2-j+j=(n+j)/2+j/2 by omega]
  have h₃ : ((2:ℚ)^(j/2))^2 * (if j%2 = 0 then 2 else 0) =
      (if j%2 = 0 then 1 else 0) * (2:ℚ)^(j+1) := by
    split
    · rw [← pow_mul, show j/2*2 = j by omega, pow_succ, one_mul]
    · ring
  unfold axis numerator fast slow
  rw [h₃, mul_assoc (2:ℚ) _ ((2:ℚ)^(j/2)), h₂]
  congr 1
  rw [add_div, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]
  congr 2
  · rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), pow_succ (2:ℚ) j]
    linear_combination 2 * D ((n+j)/2) j * h₁
  · rw [pow_succ]
    field_simp
    ring

def middle (k n : ℕ) : ℚ :=
  halfUnit n * (((n:ℚ)-1)^2 - tri k - tri ((n:ℚ)-k) + ((n:ℚ)-2)) +
    fast n k + fast n (n-k)

def bottom (k n : ℕ) : ℚ := slow n k + slow n (n-k)

theorem split_orbits (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    4*(orbits n k : ℚ) = middle k n - bottom k n + (total n k - ((n:ℚ)-2)) := by
  rw [orbit_formula n k hk hn.le, if_neg (by omega), smallValue, half,
      axis_split n k (by omega), axis_split n (n-k) (by omega),
      show (n+(n-k))%2=k%2 by omega, show (n-k)%2=(n+k)%2 by omega]
  unfold middle bottom
  ring

set_option maxHeartbeats 600000 in
private theorem fast_zero (n j a : ℕ) :
    fast (n+6) (j+6*a) - 3*4*fast (n+4) (j+4*a) +
      3*4^2*fast (n+2) (j+2*a) - 4^3*fast n j = 0 := by
  unfold fast D tri
  rw [show (n+6+(j+6*a))%2=(n+j)%2 by omega,
      show (n+4+(j+4*a))%2=(n+j)%2 by omega,
      show (n+2+(j+2*a))%2=(n+j)%2 by omega,
      show (n+6+(j+6*a))/2=(n+j)/2+3+3*a by omega,
      show (n+4+(j+4*a))/2=(n+j)/2+2+2*a by omega,
      show (n+2+(j+2*a))/2=(n+j)/2+1+a by omega]
  push_cast
  ring

set_option maxHeartbeats 600000 in
private theorem slow_zero (n j a : ℕ) (hj : j ≤ n) :
    slow (n+6) (j+6*a) - 3*2*slow (n+4) (j+4*a) +
      3*2^2*slow (n+2) (j+2*a) - 2^3*slow n j = 0 := by
  unfold slow E
  rw [show (n+6+(j+6*a))/2+(j+6*a)/2-(j+6*a)=(n+j)/2+j/2-j+3 by omega,
      show (n+4+(j+4*a))/2+(j+4*a)/2-(j+4*a)=(n+j)/2+j/2-j+2 by omega,
      show (n+2+(j+2*a))/2+(j+2*a)/2-(j+2*a)=(n+j)/2+j/2-j+1 by omega,
      show (n+6+(j+6*a))/2=(n+j)/2+3+3*a by omega,
      show (n+4+(j+4*a))/2=(n+j)/2+2+2*a by omega,
      show (n+2+(j+2*a))/2=(n+j)/2+1+a by omega,
      show (j+6*a)/2=j/2+3*a by omega,
      show (j+4*a)/2=j/2+2*a by omega,
      show (j+2*a)/2=j/2+a by omega]
  push_cast
  ring

theorem jump_middle (n k : ℕ) (hn : k ≤ n) : jump 4 (middle k) n = 0 := by
  have h₁ := fast_zero n k 0
  have h₂ := fast_zero n (n-k) 1
  simp only [mul_zero,add_zero] at h₁
  simp only [mul_one] at h₂
  unfold jump middle halfUnit tri
  rw [show n+6-k=n-k+6 by omega, show n+4-k=n-k+4 by omega, show n+2-k=n-k+2 by omega]
  push_cast
  linear_combination h₁ + h₂

theorem jump_bottom (n k : ℕ) (hn : k ≤ n) : jump 2 (bottom k) n = 0 := by
  have h₁ := slow_zero n k 0 hn
  have h₂ := slow_zero n (n-k) 1 (by omega)
  simp only [mul_zero,add_zero] at h₁
  simp only [mul_one] at h₂
  unfold jump bottom
  rw [show n+6-k=n-k+6 by omega, show n+4-k=n-k+4 by omega, show n+2-k=n-k+2 by omega]
  linear_combination h₁ + h₂

end
end Rhombus.Corona
