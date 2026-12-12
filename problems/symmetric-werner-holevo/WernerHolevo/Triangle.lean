import WernerHolevo.Gauge

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Loops

def imSqrt (n : ℕ) : ℂ := Complex.I * (Real.sqrt n : ℂ)

theorem imSqrt_sq (n : ℕ) : imSqrt n ^ 2 = -n := by
  rw [imSqrt,mul_pow,Complex.I_sq,← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,neg_one_mul]

@[simp] theorem star_imSqrt (n : ℕ) : conj (imSqrt n) = -imSqrt n := by
  simp [imSqrt]

namespace Triangle

abbrev X := Fin 3
abbrev Edge := {p : X × X // p.1 ≤ p.2}

def d : ℂ := (-1+imSqrt 7)/4
theorem abs_d : d * conj d = 1/2 := by
  simp only [d,map_div₀,map_add,map_neg,map_one,map_ofNat,star_imSqrt]
  linear_combination -(imSqrt_sq 7)/16

theorem sum_d : d + conj d = -1/2 := by
  simp only [d,map_div₀,map_add,map_neg,map_one,map_ofNat,star_imSqrt]
  ring

theorem d_ne : d ≠ 0 := by
  intro h
  have he := abs_d
  norm_num [h] at he

def M : Mat X := fun a b => if a = b then d else 1/2

theorem active (a b : X) : M a b ≠ 0 := by
  rw [M]
  split
  · exact d_ne
  norm_num

theorem size (a b : X) :
    4 * (M a b * conj (M a b)) = 1 + pick (a = b) := by
  by_cases h : a = b
  · rw [M, if_pos h,abs_d,pick_yes h]
    norm_num
  rw [M, if_neg h,map_div₀,map_one,map_ofNat,pick_no h]
  norm_num

theorem good : Good M := by
  constructor
  · intro a b
    simp [M,eq_comm]
  intro a c
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases c <;>
    simp +decide only [M,pick,↓reduceIte] <;> norm_num [map_ofNat,abs_d] <;> linear_combination sum_d / 2

def marks : X → Mark := ![⟨1,5⟩,⟨2,11⟩,⟨4,15⟩]

theorem gauge : Gauge marks 1 M (Subtype.val : Edge → X × X) where
  good := good
  enough := by
    have h : ∀ a b, 1 ≤ (marks a).freq + (marks b).freq := by decide +kernel
    exact fun a b _ => h a b
  size := fun a b _ => size a b
  hits a b _ := by
    rcases le_total a b with h|h
    · exact ⟨⟨(a,b),h⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨⟨(b,a),h⟩,Or.inr ⟨rfl,rfl⟩⟩

end Triangle
end Loops

end WernerHolevo
