import NextMoment.Only
import Mathlib.Tactic.LinearCombination

/-! Read the two coefficients using the uniqueness of the obstruction. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

variable {U : Finset s.Node} {n : ℕ}

theorem unique_sum (h : s.net.Failed U U) (hc : U.card = n)
    (hu : ∀ {W D}, s.net.Failed W D → W.card = n → W = U)
    (f : Finset s.Node → Finset s.Node → ℝ) :
    (∑ W ∈ regions s.net.a n, ∑ D ∈ s.net.family univ W, f W D) = f U U := by
  have he : s.net.family univ U = {U} := by
    ext D
    rw [mem_family univ,mem_singleton]
    exact ⟨fun t => s.failed_eq t.2,by rintro rfl; exact ⟨subset_univ _,h⟩⟩
  rw [sum_eq_single_of_mem U (mem_regions.mpr ⟨hc,h.root⟩),he,sum_singleton]
  intro W hw hn
  exact sum_eq_zero fun D hd => False.elim
    (hn (hu ((mem_family univ).mp hd).2 (mem_regions.mp hw).1))

variable (P : Parameters s.Node)

def weight := s.net.wt P univ s.core s.core

def delta (j : ℕ) := s.net.q P univ j - s.net.base.q P univ j

def price := ∑ v ∈ s.core, (1-s.net.vertex P univ v) * 2 ^ s.net.adjusted s.core v

theorem weight_pos : 0 < s.weight P := s.net.wt_pos P univ _ _

theorem delta_first : 4^s.d * s.delta P s.d = 2 * s.weight P := by
  rw [delta,s.first.leading_exact P]
  exact congrArg (fun z : ℝ => 2 * z) (s.unique_sum s.failed s.card_core
    (fun h => s.at_core h) (s.net.wt P univ))

theorem second_mass : s.net.totalMass P univ (s.d+1) =
    s.weight P * (s.net.vertex P univ s.near * P.tau s.near) := by
  have hh : s.net.totalMass P univ (s.d+1) = s.net.wt P univ s.longer s.longer :=
    s.unique_sum s.failed_longer s.card_longer (fun h => s.at_longer h) (s.net.wt P univ)
  rw [hh,weight,wt,wt,longer,prod_insert s.near_out,prod_insert s.near_out]
  ring

theorem price_total : s.net.totalNext P univ s.d = s.weight P * s.price P := by
  have hh := s.unique_sum s.failed s.card_core (fun h => s.at_core h)
    (fun W D => s.net.wt P univ W D *
      (4 * (W.card + 1 : ℝ) - s.net.cost (s.net.vertex P univ) W D))
  rw [unicyclic s.failed (s.first.min s.card_core) rfl] at hh
  exact hh

theorem delta_next :
    s.delta P (s.d+1) =
      (s.price P / 8 + s.net.vertex P univ s.near * P.tau s.near / 4) * s.delta P s.d := by
  apply mul_left_cancel₀ (by positivity : (4:ℝ)^(s.d+1) ≠ 0)
  rw [show (4:ℝ)^(s.d+1) * s.delta P (s.d+1) =
      2 * s.net.totalMass P univ (s.d+1) + s.net.totalNext P univ s.d from s.first.next_exact P,
      s.price_total,s.second_mass,pow_succ]
  linear_combination -(s.price P / 2 + s.net.vertex P univ s.near * P.tau s.near) *
    s.delta_first P

end Shape
end
end NextMoment
