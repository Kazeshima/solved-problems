import UnitalOrders.Normalize
import Mathlib.Topology.Instances.Matrix

/-! # Regularization and continuity by principal minors -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
open Filter SingularTrace.Coeff
open scoped Topology
def liftInput (A : Mat ι) (t : ℝ) := (t:ℂ) • (1 : Mat ι) + A

omit [Fintype ι] in
@[simp] theorem lift_zero (A : Mat ι) : liftInput A 0 = A := by simp [liftInput]

theorem regular (h : Central A B C) {t : ℝ} (ht : 0 < t) :
    Dominates (lhs (liftInput A t) B C) (rhs (liftInput A t) B C) := by
  let D := (t:ℂ) • (1 : Mat ι)
  have pd : D.PosDef := by
    rw [show D = diagonal (fun _ => (t:ℂ)) from Matrix.smul_one_eq_diagonal _,posDef_diagonal_iff]
    intro i
    exact_mod_cast ht
  have hd (M : Mat ι) : Commute D M := (Commute.one_left M).smul_left (t:ℂ)
  have e : sumM (liftInput A t) B C = D + sumM A B C := by simp [sumM,liftInput,D,add_assoc]
  have z : Central (liftInput A t) B C := by
    refine ⟨pd.posSemidef.add h.a,h.b,h.c,?_,?_,?_⟩ <;> rw [e]
    · exact (hd _).add_left ((hd _).symm.add_right h.u)
    · exact (hd _).add_left h.v
    · exact (hd _).add_left h.w
  exact normalize z (by rw [e]; exact pd.add_posSemidef ((h.a.add h.b).add h.c))

theorem cont_e {f : ℝ → Mat ι} (h : Continuous f) (k : ℕ) :
    Continuous (fun t => MirrorSchur.e (f t) k) := by
  simp only [MirrorSchur.e_eq]
  exact continuous_finset_sum _ fun s _ => Complex.continuous_re.comp
    (h.matrix_submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).matrix_det

omit [DecidableEq ι] in
theorem cont_trace {f : ℝ → Mat ι} (h : Continuous f) : Continuous (fun t => tr (f t)) :=
  Complex.continuous_re.comp h.matrix_trace

omit [Fintype ι] in
theorem cont_input (A : Mat ι) : Continuous (liftInput A) :=
  (Complex.continuous_ofReal.smul continuous_const).add continuous_const

theorem cont_left (A B C : Mat ι) :
    Continuous (fun t => lhs (liftInput A t) B C) := by
  unfold lhs cubes sumM
  exact ((((cont_input A).pow 3).add continuous_const |>.add continuous_const).const_smul (6:ℤ)).add
    ((((cont_input A).add continuous_const).add continuous_const).pow 3)

theorem cont_right (A B C : Mat ι) :
    Continuous (fun t => rhs (liftInput A t) B C) := by
  unfold rhs prodM squares sumM
  exact ((((cont_input A).add continuous_const).add continuous_const).matrix_mul
    ((((cont_input A).pow 2).add continuous_const).add continuous_const)).const_smul (5:ℤ)

theorem at_zero {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ t, 0 < t → f t ≤ g t) : f 0 ≤ g 0 := by
  apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
    (hg.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

end
end UnitalOrders
