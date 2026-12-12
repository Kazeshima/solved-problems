import NextMoment.Transform

/-! Magnetization from a physical partition and a distinguished site. -/

namespace NextMoment
noncomputable section
namespace HighField
open PowerSeries Finset
variable {P Q : Series} {n i d : ℕ}

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def partition (M : Gas (V × I)) (b : V → ℝ) :=
  uniform V (M.Z (b ∘ Prod.fst))

def pinned (M : Gas (V × I)) (a : V) (x : I) (b : V → ℝ) :=
  uniform V (M.N (b ∘ Prod.fst) a x)

def down (M : Gas (V × I)) (a : V) (x : I) (b : V → ℝ) :=
  pinned M a x b * (partition M b)⁻¹

def magnetization (M : Gas (V × I)) (a : V) (x : I) (b : V → ℝ) :=
  1 - C ℝ 2 * (X * down M a x b)

@[simp] theorem partition_unit (M : Gas (V × I)) (b : V → ℝ) :
    constantCoeff ℝ (partition M b) = 1 := by
  rw [partition,constant_uniform,Gas.Z,Gas.constant_part]

theorem down_mul (M : Gas (V × I)) (a : V) (x : I) (b : V → ℝ) :
    down M a x b * partition M b = pinned M a x b := by
  rw [down,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]

theorem difference (M : Gas (V × I)) (B : Gas (V × Unit)) (a : V) (x : I) (b : V → ℝ) :
    (down B a () b - down M a x b) * uniform V (Cover.denominator M B b) =
    uniform V (Cover.numerator M B a x b) := by
  rw [Cover.denominator,Cover.numerator,map_mul,map_sub,map_mul,map_mul]
  change (_ - _) * (partition M b * partition B b) =
    pinned B a () b * partition M b - pinned M a x b * partition B b
  rw [sub_mul,mul_comm (partition M b),← mul_assoc,down_mul,
    mul_comm (partition B b),← mul_assoc (down M a x b),down_mul]

omit [Fintype V] [DecidableEq V] in
theorem division_congr (d : ℕ) {Y Z : MvPolynomial V ℝ} (h : P * uniform V Z = uniform V Y)
    (hz : constantCoeff ℝ (uniform V Z) = 1) :
    X^(d+1) ∣ P - uniform V (Cover.divide Y Z d) := by
  have he : uniform V (Cover.divide Y Z d) = P * (1 - (1 - uniform V Z)^(d+1)) := by
    rw [Cover.divide,map_mul,map_sum,← h]
    simp only [map_pow,map_sub,map_one]
    rw [mul_assoc,mul_comm (uniform V Z)]
    have hg := geom_sum_mul_neg (1-uniform V Z) (d+1)
    rw [sub_sub_cancel] at hg
    rw [hg]
  rw [he,mul_sub,mul_one,sub_sub_cancel]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    (X_dvd_iff.mpr (by simp [hz])) _) _

theorem ratio_congr (M : Gas (V × I)) (B : Gas (V × Unit)) (a : V) (x : I) (b : V → ℝ)
    (d : ℕ) : X^(d+1) ∣ down B a () b - down M a x b - uniform V (Cover.ratio M B a x b d) := by
  apply division_congr d (difference M B a x b)
  rw [Cover.denominator,map_mul]
  change constantCoeff ℝ (partition M b * partition B b) = _
  simp

end HighField
end
end NextMoment
