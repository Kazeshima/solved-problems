import WernerHolevo.Ports

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-- Reciprocal of the positive square root of 2. -/
def halfRoot : ℂ := Complex.ofReal (Real.sqrt 2) / 2

@[simp] theorem star_halfRoot : conj halfRoot = halfRoot := by simp [halfRoot,map_ofNat]

@[simp] theorem halfRoot_sq : halfRoot * halfRoot = 1/2 := by
  rw [halfRoot,div_mul_div_comm,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem halfRoot_ne : halfRoot ≠ 0 := by
  intro h
  have he := halfRoot_sq
  norm_num [h] at he

namespace Axis

/-- True selects the Hadamard basis. False selects the two coordinate
    axes with their roles interchanged between layers. -/
def u (d t x : Bool) : ℂ :=
  if d then halfRoot else if x=t then 1 else 0

def v (d t x : Bool) : ℂ :=
  if d then if x then -halfRoot else halfRoot else if x=t then 0 else 1

theorem orth (d t x y : Bool) :
    u d t x * conj (u d t y) + v d t x * conj (v d t y) = pick (x=y) := by
  cases d <;> cases t <;> cases x <;> cases y <;> norm_num [u,v,pick]

theorem dot (d t : Bool) (a b c e : ℂ) :
    (∑ y, (a * v d t y + b * u d t y) * conj (c * v d t y + e * u d t y)) =
      a * conj c + b * conj e := by
  cases d
  · cases t <;> simp [u,v,Fintype.sum_bool,add_comm]
  simp [u,v,Fintype.sum_bool]
  linear_combination 2 * (a * conj c + b * conj e) * halfRoot_sq

end Axis

end SparseWH
