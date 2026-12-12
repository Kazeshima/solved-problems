import LocalConvex.Formal
import LocalConvex.Representation

/-! From a formal differential equation to a polynomial ODE near zero. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

variable {s : PowerSeries ℝ} {f : ℝ → ℝ}

theorem Represents.iterated (h : Represents s f) (he : Exponential s) (j : ℕ) :
    Exponential ((derivative ℝ)^[j] s) ∧
    Represents ((derivative ℝ)^[j] s) (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using And.intro he h
  | succ j ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ]
    exact ⟨ih.1.deriv, ih.2.deriv ih.1⟩

theorem formal_to_analytic (h : Represents s f) (he : Exponential s)
    (hf : FormalDFinite s) : DFinite f := by
  obtain ⟨m,p,hm,hp⟩ := hf
  have hh := Represents.sum
    (fun j => (p j : PowerSeries ℝ) * (derivative ℝ)^[j] s)
    (fun j x => (p j).eval x * iteratedDeriv j f x)
    (fun j => (h.iterated he j).2.polynomial (p j)) (m+1)
  rw [hp] at hh
  refine ⟨m,p,hm,?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hh] with x hx
  simpa only [ode,map_zero,zero_mul,tsum_zero,eq_comm] using hx.tsum_eq

end
end LocalConvex
