import StarCover.Edge

/-! Walsh expansion of the conditional mean of a spin with no field. -/

namespace StarCover
noncomputable section
open Real

def peak (p q r : ℝ) := tanh (p+q+r)
def flipOne (p q r : ℝ) := tanh (-p+q+r)

def linear (p q r : ℝ) :=
  (peak p q r - flipOne p q r + flipOne q r p + flipOne r p q) / 4

def cube (p q r : ℝ) :=
  (flipOne p q r + flipOne q r p + flipOne r p q - peak p q r) / 4

theorem peak_next (p q r : ℝ) : peak q r p = peak p q r := by
  unfold peak
  congr 1
  ring

theorem cube_next (p q r : ℝ) : cube q r p = cube p q r := by
  unfold cube
  rw [peak_next p]
  ring

theorem same (p q r : ℝ) : pull p (q+r) = peak p q r - flipOne p q r := by
  unfold pull peak flipOne
  rw [show p-(q+r) = -(-p+q+r) by ring,tanh_neg,← add_assoc,sub_eq_add_neg]

theorem different (p q r : ℝ) : pull p (q-r) = flipOne q r p + flipOne r p q := by
  unfold pull flipOne
  rw [show p+(q-r) = -r+p+q by ring, show p-(q-r) = -q+r+p by ring,add_comm]

theorem cube_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    0 < cube p q r := by
  have he := edge_mem (p := p) hq hr
  have ha : 0 < pull p (q+r) := by
    have hu := sinh_pos_iff.mpr (show 0 < 2*p by linarith)
    rw [← pull_eq p (q+r)] at hu
    exact pos_of_mul_pos_left hu (product_pos _ _).le
  have hh : pull p (q+r) < pull p (q-r) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-edge p q r))
    rw [pull_cross]
    linarith only [mul_pos he.1 ha]
  rw [same,different] at hh
  unfold cube
  linarith

theorem linear_eq {p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    linear p q r = cube p q r * ratio (edge p q r) := by
  have hs := (edge_mem (p := p) hq hr).1
  have he := pull_cross p q r
  rw [same,different] at he
  unfold ratio linear cube
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  linarith only [he]

/-- The nonzero cubic term has the opposite sign in the real spin
variables. Multiplication by i changes this sign in the Xᵢ basis. -/
theorem conditional {p q r i j k : ℝ}
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1) :
    tanh (p*i+q*j+r*k) = linear p q r*i + linear q r p*j + linear r p q*k -
      cube p q r*i*j*k := by
  unfold linear cube
  rw [peak_next q,peak_next p]
  have h0 : tanh (-p-q-r) = -peak p q r := by
    rw [show -p-q-r = -(p+q+r) by ring,tanh_neg]; rfl
  have h1 : tanh (p-q-r) = -flipOne p q r := by
    rw [show p-q-r = -(-p+q+r) by ring,tanh_neg]; rfl
  have h2 : tanh (-p+q-r) = -flipOne q r p := by
    rw [show -p+q-r = -(-q+r+p) by ring,tanh_neg]; rfl
  have h3 : tanh (-p-q+r) = -flipOne r p q := by
    rw [show -p-q+r = -(-r+p+q) by ring,tanh_neg]; rfl
  have h4 : tanh (p+q-r) = flipOne r p q := by
    rw [show p+q-r = -r+p+q by ring]; rfl
  have h5 : tanh (p-q+r) = flipOne q r p := by
    rw [show p-q+r = -q+r+p by ring]; rfl
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    simp only [mul_one,mul_neg,← sub_eq_add_neg,h0,h1,h2,h3,h4,h5] <;>
    unfold peak flipOne <;> ring

theorem conditional_ratio {p q r i j k : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1) :
    tanh (p*i+q*j+r*k) = cube p q r * (ratio (edge p q r)*i + ratio (edge q r p)*j +
      ratio (edge r p q)*k - i*j*k) := by
  rw [conditional hi hj hk, linear_eq hq hr, linear_eq hr hp, linear_eq hp hq,
    cube_next q, cube_next p]
  ring

end
end StarCover
