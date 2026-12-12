import StarCover.Factor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Explicit factorization at all eight boundary configurations. -/

namespace StarCover
noncomputable section
open Real

theorem star_triangle {p q r i j k : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (hk : k = 1 ∨ k = -1) :
    cosh (p*i+q*j+r*k) = scale p q r *
      (1+edge p q r*j*k)*(1+edge q r p*k*i)*(1+edge r p q*i*j) := by
  have h0 := scaled_pos hp hq hr
  have h1 := scaled_neg hp hq hr
  have h2 := scaled_neg hq hr hp
  have h3 := scaled_neg hr hp hq
  rw [scale_next p] at h2
  rw [scale_next q,scale_next p] at h3
  have e0 : cosh (-p-q-r) = posCorner p q r := by
    rw [show -p-q-r = -(p+q+r) by ring,cosh_neg]; rfl
  have e1 : cosh (p-q-r) = negCorner p q r := by
    rw [show p-q-r = -(-p+q+r) by ring,cosh_neg]; rfl
  have e2 : cosh (-p+q-r) = negCorner q r p := by
    rw [show -p+q-r = -(-q+r+p) by ring,cosh_neg]; rfl
  have e3 : cosh (-p-q+r) = negCorner r p q := by
    rw [show -p-q+r = -(-r+p+q) by ring,cosh_neg]; rfl
  have e4 : cosh (p+q-r) = negCorner r p q := by
    rw [show p+q-r = -r+p+q by ring]; rfl
  have e5 : cosh (p-q+r) = negCorner q r p := by
    rw [show p-q+r = -q+r+p by ring]; rfl
  have e6 : cosh (-p+q+r) = negCorner p q r := rfl
  have e7 : cosh (p+q+r) = posCorner p q r := rfl
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    simp only [mul_one,mul_neg,← sub_eq_add_neg,neg_neg,e0,e1,e2,e3,e4,e5,e6,e7,
      h0,h1,h2,h3] <;> ring

theorem remove_edge {s i j : ℝ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    (1+s*i*j) * (1-s*i*j) = 1-s^2 := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> ring

theorem edge_realization {s : ℝ} (h : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ tanh k = s ∧
      ∀ x : ℝ, x = 1 ∨ x = -1 → exp (k*x) = cosh k*(1+s*x) := by
  have hm := sub_pos.mpr h.2
  let k := log ((1+s)/(1-s))/2
  have hp : 1 < (1+s)/(1-s) := (one_lt_div hm).mpr (by linarith [h.1])
  have he : exp (2*k) = (1+s)/(1-s) := by
    dsimp [k]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (zero_lt_one.trans hp)]
  have he' : exp k * exp k * (1-s) = 1+s := by
    rw [← exp_add,← two_mul,he,div_mul_cancel₀ _ hm.ne']
  have hc : tanh k = s := by
    rw [tanh_eq_sinh_div_cosh,div_eq_iff (cosh_pos _).ne',sinh_eq,cosh_eq,exp_neg]
    have hn := exp_pos k
    field_simp
    linarith only [he']
  refine ⟨k,div_pos (log_pos hp) (by norm_num),hc,?_⟩
  have hh : cosh k*s = sinh k := by rw [← hc,tanh_eq_sinh_div_cosh,mul_div_cancel₀ _
    (cosh_pos _).ne']
  intro x hx
  rcases hx with rfl|rfl <;> rw [mul_add,← mul_assoc,hh,cosh_eq,sinh_eq] <;>
    simp only [mul_one,mul_neg] <;> ring

end
end StarCover
