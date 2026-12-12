import LocalConvex.Representation
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Products of real functions represented by formal series. -/
namespace LocalConvex
noncomputable section
open Filter Topology PowerSeries

variable {s t : PowerSeries ℝ} {f g : ℝ → ℝ}

theorem Represents.mul (h : Represents s f) (h' : Represents t g) :
    Represents (s*t) (fun x => f x * g x) := by
  filter_upwards [h,h'] with x hx hx'
  have ha := summable_norm_iff.mpr hx.summable
  have hb := summable_norm_iff.mpr hx'.summable
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [hx.tsum_eq,hx'.tsum_eq] at he
  rw [he]
  refine ((summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm.hasSum).congr
    (fun I => ?_)
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mem_antidiagonal.mp hd,pow_add]
  ring

theorem Represents.pow (h : Represents s f) (j : ℕ) :
    Represents (s^j) (fun x => f x ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    apply Eventually.of_forall
    intro x
    apply (hasSum_nat_add_iff' 1).mp
    simp [coeff_one]
    exact hasSum_zero
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem Represents.relation (h : Represents s f) (m : ℕ) (p : ℕ → Polynomial ℝ)
    (hp : ∑ j ∈ Finset.range (m+1), (p j : PowerSeries ℝ) * s^j = 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∑ j ∈ Finset.range (m+1), (p j).eval x * (f x)^j = 0 := by
  have hh := Represents.sum (fun j => (p j : PowerSeries ℝ) * s ^ j)
    (fun j x => (p j).eval x * f x ^ j)
    (fun j => (h.pow j).polynomial (p j)) (m+1)
  rw [hp] at hh
  filter_upwards [hh] with x hx
  simpa only [map_zero,zero_mul,tsum_zero,eq_comm] using hx.tsum_eq

end
end LocalConvex
