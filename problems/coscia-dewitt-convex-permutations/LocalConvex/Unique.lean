import LocalConvex.Equation
import LocalConvex.Uniform

/-! The boundary value at infinity determines the scalar solution. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {k i : ℕ} {q : ℝ}

theorem bounded_zero (hq : 0 ≤ q) (h : 2*q < 1) (k : ℕ) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ i, u i = u (i+1) - q^(i+k+2)*u (i+k+1)) (i : ℕ) : u i = 0 := by
  by_contra hn
  let ε := |u i| / 3
  have he : 0 < ε := div_pos (abs_pos.mpr hn) (by norm_num)
  have hq' : q ≤ 1 := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hu) ε he)
  have claim : ∀ d j : ℕ, N ≤ j+d → |u j| ≤ ε*(1+q^j) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hh := hN j (by omega)
      rw [Real.dist_eq,sub_zero] at hh
      exact hh.le.trans (le_mul_of_one_le_right he.le (le_add_of_nonneg_right (pow_nonneg hq _)))
    | succ d ih =>
      intro j hj
      have ha := ih (j+1) (by omega)
      have hb := ih (j+k+1) (by omega)
      have h₂ : |u (j+k+1)| ≤ ε*2 :=
        hb.trans (mul_le_mul_of_nonneg_left (by have := pow_le_one₀ hq hq' (n:=j+k+1); linarith) he.le)
      have ha' := mul_le_mul
        (pow_le_pow_of_le_one hq hq' (show j+2 ≤ j+k+2 by omega)) h₂
        (abs_nonneg _) (pow_nonneg hq _)
      calc
        _ = |u (j+1) - q^(j+k+2)*u (j+k+1)| := congrArg _ (hs j)
        _ ≤ |u (j+1)| + |q^(j+k+2)*u (j+k+1)| := abs_sub _ _
        _ ≤ ε*(1+q^(j+1)) + q^(j+2)*(ε*2) := by
          rw [abs_mul,abs_of_nonneg (pow_nonneg hq _)]
          exact add_le_add ha ha'
        _ ≤ _ := by
          have hsmall : q + 2*q^2 ≤ 1 := by nlinarith
          have hc := mul_le_mul_of_nonneg_left hsmall (mul_nonneg he.le (pow_nonneg hq j))
          rw [pow_add,pow_add]
          linarith
  have hbound := claim N i (by omega)
  have hc := mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq' (n:=i)) he.le
  have hh : |u i| = 3*ε := by unfold ε; ring
  linarith

theorem normalized (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) (i : ℕ) :
    B k i q = total k q * P k i q := by
  have ha : |q| < 1 := by rw [abs_of_nonneg hq]; linarith
  let u := fun j => B k j q - total k q * P k j q
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (B_limit hk hq h).sub ((P_limit ha k).const_mul (total k q))
  have hs : ∀ j, u j = u (j+1) - q^(j+k+2) * u (j+k+1) := by
    intro j
    unfold u
    rw [B_step hk hk' hq h j,P_rec ha k j]
    ring
  exact sub_eq_zero.mp (bounded_zero hq h k u hu hs i)

end
end LocalConvex
