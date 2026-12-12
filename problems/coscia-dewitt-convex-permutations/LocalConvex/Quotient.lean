import LocalConvex.Unique

/-! A meromorphic continuation of the ordinary generating function. -/
namespace LocalConvex
noncomputable section

def Δ (k : ℕ) (q : ℝ) :=
  if k = 1 then (1-q)*P k 1 q - q^3*P k 2 q
  else (1-q)*P k 1 q - q^2*P k 2 q - q^4*P k 3 q

def den (k : ℕ) (q : ℝ) := (1-q)*Δ k q

def num (k : ℕ) (q : ℝ) :=
  (1-q)*den k q + 2*q*(1 - (1-q)*(q*P k 1 q + extra k*q^2*P k 2 q))

variable {q : ℝ} {k : ℕ}

theorem delta_total (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    Δ k q * total k q = 1 := by
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · have he := B_one hq h
    simp only [normalized hk hk' hq h] at he
    rw [Δ,if_pos rfl]
    linear_combination he
  · have he := B_two hq h
    simp only [normalized hk hk' hq h] at he
    rw [Δ,if_neg (by decide : (2:ℕ) ≠ 1)]
    linear_combination he

theorem den_ne (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    den k q ≠ 0 := by
  have ht := delta_total hk hk' hq h
  exact mul_ne_zero (by linarith) (left_ne_zero_of_mul (by rw [ht]; exact one_ne_zero))

theorem quotient (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    F k q = num k q / den k q := by
  have hu := series_eq hk hk' hq h
  simp only [normalized hk hk' hq h] at hu
  rw [eq_div_iff (den_ne hk hk' hq h),num,den]
  linear_combination (Δ k q)*hu +
    (2*q*(1-(1-q)*(q*P k 1 q + extra k*q^2*P k 2 q)))*(delta_total hk hk' hq h)

theorem Δ_analytic (hq : |q| < 1) (k : ℕ) : AnalyticAt ℝ (Δ k) q := by
  have hi : AnalyticAt ℝ (fun x : ℝ => x) q := analyticAt_id
  have hc : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) q := analyticAt_const
  have hp := (hc.sub hi).mul (P_analytic hq k 1)
  unfold Δ
  by_cases hk : k = 1
  · simp only [if_pos hk]
    exact hp.sub ((hi.pow 3).mul (P_analytic hq k 2))
  · simp only [if_neg hk]
    exact (hp.sub ((hi.pow 2).mul (P_analytic hq k 2))).sub
      ((hi.pow 4).mul (P_analytic hq k 3))

theorem den_analytic (hq : |q| < 1) (k : ℕ) : AnalyticAt ℝ (den k) q :=
  (analyticAt_const.sub analyticAt_id).mul (Δ_analytic hq k)

theorem num_analytic (hq : |q| < 1) (k : ℕ) : AnalyticAt ℝ (num k) q := by
  have hi : AnalyticAt ℝ (fun x : ℝ => x) q := analyticAt_id
  have hc : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) q := analyticAt_const
  exact ((hc.sub hi).mul (den_analytic hq k)).add
    ((analyticAt_const.mul hi).mul (hc.sub ((hc.sub hi).mul
      ((hi.mul (P_analytic hq k 1)).add
        ((analyticAt_const.mul (hi.pow 2)).mul (P_analytic hq k 2))))))

end
end LocalConvex
