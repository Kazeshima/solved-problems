import LocalConvex.Radius

/-! Termwise differentiation and polynomial operations on convergent series. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

variable {s t : PowerSeries ℝ} {f g : ℝ → ℝ}

theorem Represents.deriv (h : Represents s f) (he : Exponential s) :
    Represents (derivative ℝ s) (_root_.deriv f) := by
  let G := fun n : ℕ => fun x : ℝ => coeff ℝ (n+1) s * x^(n+1)
  let H := fun n : ℕ => fun x : ℝ => coeff ℝ n (derivative ℝ s) * x^n
  have hd : ∀ n : ℕ, ∀ x : ℝ, HasDerivAt (G n) (H n x) x := by
    intro n x
    unfold G H
    simpa only [coeff_derivative,Nat.cast_succ,Nat.succ_sub_one,mul_assoc]
      using (hasDerivAt_pow (n+1) x).const_mul (coeff ℝ (n+1) s)
  obtain ⟨r,hr,u,hu,hb⟩ := he.deriv.major
  have h₀ : (0:ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have h₁ : Summable (fun n => G n 0) := by simp [G]; exact summable_zero
  have h₂ : ∀ᶠ z in 𝓝 (0:ℝ), f z = (∑' n, G n z) + coeff ℝ 0 s := by
    filter_upwards [h] with z hz
    have hg := ((hasSum_nat_add_iff' 1).mpr hz).tsum_eq
    simp only [Finset.sum_range_one,pow_zero,mul_one] at hg
    exact (eq_sub_iff_add_eq.mp hg).symm
  filter_upwards [h₂.eventually_nhds,isOpen_Ioo.mem_nhds h₀] with x hx hx'
  have hg := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => hd n x) hb h₀ h₁ hx'
  have hd' := ((hg.add_const (coeff ℝ 0 s)).congr_of_eventuallyEq (f₁:=f) hx).deriv
  rw [hd']
  exact (Summable.of_norm_bounded (f:=fun n => H n x) u hu (fun n => hb n x hx')).hasSum

theorem Represents.add (h : Represents s f) (h' : Represents t g) :
    Represents (s+t) (fun x => f x + g x) := by
  filter_upwards [h,h'] with x hx hx'
  simpa only [map_add,add_mul] using hx.add hx'

theorem Represents.C_mul (h : Represents s f) (a : ℝ) :
    Represents (C ℝ a * s) (fun x => a * f x) := by
  filter_upwards [h] with x hx
  simpa only [coeff_C_mul,mul_assoc] using hx.mul_left a

theorem Represents.X_mul (h : Represents s f) :
    Represents (X * s) (fun x => x * f x) := by
  filter_upwards [h] with x hx
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,coeff_zero_X_mul,zero_mul,sub_zero,coeff_succ_X_mul,
    pow_succ,← mul_assoc]
  rw [mul_comm x]
  exact hx.mul_right x

theorem Represents.polynomial (h : Represents s f) (p : Polynomial ℝ) :
    Represents ((p : PowerSeries ℝ) * s) (fun x => p.eval x * f x) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [Polynomial.coe_C,Polynomial.eval_C] using h.C_mul a
  | add p q hp hq =>
    simp only [Polynomial.coe_add,Polynomial.eval_add,add_mul]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (Polynomial.C a),mul_assoc]
    simp only [Polynomial.coe_mul,Polynomial.coe_X,Polynomial.eval_mul,Polynomial.eval_X,
      mul_assoc]
    simpa only [Polynomial.coe_mul,Polynomial.coe_X,Polynomial.eval_mul,Polynomial.eval_X,
      mul_assoc] using ih.X_mul

theorem Represents.sum (a : ℕ → PowerSeries ℝ) (b : ℕ → ℝ → ℝ)
    (h : ∀ j, Represents (a j) (b j)) (m : ℕ) :
    Represents (∑ j ∈ Finset.range m, a j) (fun x => ∑ j ∈ Finset.range m, b j x) := by
  induction m with
  | zero => simp [Represents]; exact hasSum_zero
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h m)

end
end LocalConvex
