import SmallCoupling.Reflection

/-! Charges n-1, n-3, ... sample every positive energy with one quarter of its multiplicity. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

def alternate (d : ℤ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d 0
  | n+2 => alternate d n + d (n+1)

theorem alternate_eq {d b : ℤ → ℕ} (h : ∀ i, d i = b i + b (i-1)) (z : b (-1) = 0)
    (n : ℕ) :
    alternate d n = ∑ i ∈ Finset.range n, b i := by
  induction n using Nat.twoStepInduction with
  | zero => simp [alternate]
  | one => simp [alternate,h,z]
  | more n hn _ =>
    rw [alternate,hn,h,add_sub_cancel_right,Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    omega

namespace Conjugated

variable {q N C : Op V} {n : ℕ} (a : Conjugated q N C (2*n)) {E : ℝ}
  [FiniteDimensional ℂ V]

include a

theorem quarter (e : E ≠ 0) :
    finrank ℂ (space q E) = 4 * alternate (sectorDim q N E) n := by
  let b := bottomDim q N E
  have z : b (-1) = 0 := by
    unfold b bottomDim
    rw [a.absent _ (Or.inl (by decide)),finrank_bot]
  have u : b ((2*n:ℕ):ℤ) = 0 := by
    rw [show b _ = _ from a.mirror e ((2*n:ℕ):ℤ)]
    convert z using 2
    omega
  have eq : ∑ j ∈ Finset.range n, b ((n+j:ℕ):ℤ) = ∑ i ∈ Finset.range n, b i := by
    rw [← Finset.sum_range_reflect (fun j => b j)]
    apply Finset.sum_congr rfl
    intro i hi
    have d := Finset.mem_range.mp hi
    change bottomDim q N E _ = bottomDim q N E _
    rw [a.mirror e ((n+i:ℕ):ℤ)]
    congr 1
    omega
  have r : finrank ℂ (bottom q E) = ∑ i ∈ Finset.range (2*n+1), b i :=
    a.total _ (fun _ hx => a.stable hx)
  rw [doublets a.nil e,r,Finset.sum_range_succ,u,add_zero,two_mul n,
    Finset.sum_range_add,eq,alternate_eq (a.sector e) z]
  unfold b
  omega

end Conjugated
end SmallCoupling
