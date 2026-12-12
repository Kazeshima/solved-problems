import SmallCoupling.Intersection
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A diagonal norm formula on selected spans of an orthonormal eigenbasis. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

variable {m p : ℕ} (b : OrthonormalBasis (Fin m) ℂ V)

def part (j : Fin p ↪ Fin m) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (b ∘ j))

theorem part_dim (j : Fin p ↪ Fin m) : finrank ℂ (part b j) = p :=
  (finrank_span_eq_card (b.orthonormal.linearIndependent.comp j j.injective)).trans
    (Fintype.card_fin _)

theorem part_zero (j : Fin p ↪ Fin m) {v : V} (hv : v ∈ part b j)
    {i : Fin m} (h : i ∉ Set.range j) : b.repr v i = 0 := by
  rw [b.repr_apply_apply]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    exact b.orthonormal.inner_eq_zero (fun t => h ⟨k,t.symm⟩)
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
  | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]

theorem parseval (v : V) : ‖v‖^2 = ∑ i, ‖b.repr v i‖^2 := by
  rw [← PiLp.norm_sq_eq_of_L2,b.repr.norm_map]

structure Ordered (a : Op V) (b : OrthonormalBasis (Fin m) ℂ V) (f : Fin m → ℝ) : Prop where
  act : ∀ i, a (b i) = (f i:ℂ) • b i
  coor : ∀ v i, b.repr (a v) i = (f i:ℂ) * b.repr v i
  order : Monotone (fun i => |f i|)

namespace Ordered
variable {b} {a : Op V} {f : Fin m → ℝ}

theorem norm_sq (h : Ordered a b f) (v : V) :
    ‖a v‖^2 = ∑ i, (|f i| * ‖b.repr v i‖)^2 := by
  rw [parseval b]
  simp only [h.coor,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem scale (b : OrthonormalBasis (Fin m) ℂ V) (v : V) (r : ℝ) :
    (r*‖v‖)^2 = ∑ i, (r*‖b.repr v i‖)^2 := by
  rw [mul_pow,parseval b,Finset.mul_sum]
  simp only [mul_pow]

end Ordered
end SmallCoupling
