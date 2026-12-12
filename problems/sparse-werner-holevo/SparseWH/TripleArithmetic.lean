import SparseWH.TwinEdges

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Three

variable {a b c p q r x y z u v : ℂ}

/-- The two occupied edge columns span the orthogonal complement of
    the constant column on their three common indices. -/
theorem flat (ha : a+b+c=0) (hp : p+q+r=0) (ht : a*conj p+b*conj q+c*conj r=0)
    (hn : 2*(a*conj a+b*conj b+c*conj c)=5) (hne : p ≠ 0)
    (hx : a*conj x+b*conj y+c*conj z=0)
    (hy : p*conj x+q*conj y+r*conj z=0) : x=y ∧ y=z := by
  have det : a*q-b*p ≠ 0 := by
    intro he
    have H : a*r-c*p=0 := by linear_combination a*hp - p*ha - he
    have h1 := congrArg (starRingEnd ℂ) he
    have h2 := congrArg (starRingEnd ℂ) H
    simp only [map_sub,map_mul,map_zero] at h1 h2
    have hu : conj p = 0 := by
      linear_combination (2 * conj a * ht - 2 * b * h1 - 2 * c * h2 - conj p * hn) / 5
    exact hne ((map_eq_zero _).mp hu)
  have he : x=z := by
    apply (starRingEnd ℂ).injective
    apply mul_left_cancel₀ det
    linear_combination q*hx-b*hy - q*conj z*ha + b*conj z*hp
  have hf : y=z := by
    apply (starRingEnd ℂ).injective
    apply mul_left_cancel₀ det
    linear_combination a*hy-p*hx - a*conj z*hp + p*conj z*ha
  exact ⟨he.trans hf.symm,hf⟩

/-- With the two diagonal entries fixed, each edge value has a fixed
    square. Three signed copies of a nonzero complex number cannot cancel. -/
theorem sign (h : a*conj a + b*conj b + c*conj c=5/2)
    (ha : a*conj a+v*conj v=1) (hb : b*conj b+v*conj v=1)
    (hc : c*conj c+v*conj v=1)
    (ha' : u*conj a+a*conj v=0) (hb' : u*conj b+b*conj v=0)
    (hc' : u*conj c+c*conj v=0) (hs : a+b+c=0) (hne : a ≠ 0) : False := by
  have hv : conj v ≠ 0 := by
    intro he
    rw [he,mul_zero] at ha hb hc
    apply one_ne_zero (α := ℂ)
    linear_combination 2 * (h - ha - hb - hc)
  have he : a^2=b^2 := by
    apply mul_right_cancel₀ hv
    linear_combination a*ha' - b*hb' - u*ha + u*hb
  have hf : a^2=c^2 := by
    apply mul_right_cancel₀ hv
    linear_combination a*ha' - c*hc' - u*ha + u*hc
  apply hne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hb|hb <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf with hc|hc
  · linear_combination (hs+hb+hc)/3
  · linear_combination hs+hb-hc
  · linear_combination hs-hb+hc
  linear_combination hb+hc-hs

end Three

end Five

end SparseWH
