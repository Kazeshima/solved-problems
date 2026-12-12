import PauliPeriod.Tomography
import PauliPeriod.Regular
import PauliPeriod.Raw
import PauliPeriod.Ratio

/-! Every transfer entry is the trace of a dyadically periodic gate.
Fixed-entry Galois symmetry bounds its root orders uniformly. -/

namespace PauliPeriod

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
variable {A R U W : Unitary V} {k n p r : ℕ}

theorem reflected_power (h : Stage (Paulis _) k A) (e : R ∈ Paulis V)
    (inv : R * A * R⁻¹ = A⁻¹) : A^(2^(k+2)) = 1 := by
  induction k generalizing A with
  | zero => exact pauli_four h
  | succ k ih =>
    have t : bracket A R = A^2 := by
      have m := congrArg Inv.inv inv
      simp only [mul_inv_rev, inv_inv,← mul_assoc] at m
      rw [bracket, mul_assoc A R, mul_assoc A (R*A⁻¹), m, sq]
    have b := stage_bracket.mp h R e
    rw [t] at b
    rw [pow_succ',pow_mul]
    apply ih b
    rw [show R * A^2 * R⁻¹ = (R*A*R⁻¹)^2 by simp only [sq]; group,inv,inv_pow]

theorem probe_power (h : Stage (Paulis _) (k+1) U) (i : Test V) :
    (probe U i)^(2^(k+2)) = 1 := by
  let P := axisU i.1 (dualize V i.2.1)
  let R := axisU i.2.2.1 (dualize V i.2.2.2)
  have w : Stage (Paulis _) k (U*P*U⁻¹*R) :=
    (stage_succ.mp h P (axisU_mem _ _)).right (axisU_mem _ _)
  have u : (U*P*U⁻¹)^2 = 1 := square_conjugate (axisU_inv _ _) _
  have v : R^2 = 1 := axisU_inv _ _
  have a {G : Type} [Group G] {x : G} (t : x^2 = 1) : x⁻¹ = x := by
    rw [sq] at t
    exact inv_eq_of_mul_eq_one_right t
  apply reflected_power w (e := show R ∈ Paulis V from axisU_mem _ _)
  rw [mul_inv_rev,a u,← mul_assoc R (U*P*U⁻¹),mul_inv_cancel_right,a v]

theorem Regular.probe (h : Regular p U) (i : Test V) : Regular p (probe U i) :=
  ((h.mul (regular_pauli _ (axisU_mem _ _))).mul h.inv).mul (regular_pauli _ (axisU_mem _ _))

omit [AddCommGroup V] [Module Bit V] in
theorem Regular.eigen (h : Regular p U) (d : Fintype.card V ≤ 2^n)
    (e : U^(2^r) = 1) {x : ℂ} (t : Eigen U.val x) :
    x^(2^(p+n+2)) = 1 := by
  obtain ⟨σ,hi,g⟩ := fifth_action (p+r)
  have u := t.dyadic r
  rw [← val_pow,e,val_one] at u
  have v : x^(2^r) = 1 := by
    have q : Eigen ((1 : ℂ) • (1 : Matrix V V ℂ)) (x^(2^r)) := by rwa [one_smul]
    exact q.scalar
  obtain ⟨a,ha,w⟩ := h _ (by omega) _ hi g
  exact t.bounded_odd d ha w (g x (extend_root (by omega) v)) v

theorem probe_roots (h : Stage (Paulis _) (k+1) U)
    (s : Regular p U) (d : Fintype.card V ≤ 2^n) (i : Test V) :
    ∀ x ∈ (probe U i).val.charpoly.roots, x^(2^(p+n+2)) = 1 :=
  fun _ e => (s.probe i).eigen d (probe_power h i) (eigen_roots.mpr e)

end
end PauliPeriod
