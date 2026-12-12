import PauliPeriod.Stable
import PauliPeriod.Ratio

/-! A weaker symmetry, allowing an arbitrary odd multiplier of the iterate.
It is useful for gates with algebraic entries. -/

namespace PauliPeriod

noncomputable section

open Function Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {n p r u : ℕ} {σ : RingAut ℂ}

theorem Eigen.bounded_odd {x : ℂ} (h : Eigen A x) (d : Fintype.card V ≤ 2^n)
    (hu : Odd u) (g : actMat (σ^(2^p*u)) A = A)
    (e : σ x = x^5) (t : x^(2^r) = 1) : x^(2^(p+n+2)) = 1 := by
  obtain ⟨v,hv,w⟩ := h.short d (c := 1) one_ne_zero (σ := σ^(2^p*u)) (by rw [g,one_smul])
  apply fifth_bound e t (hu.mul hv)
  have E : sweep (σ^(2^p*u)) 1 = σ^[2^p*u] := by
    funext z
    rw [sweep,aut_iter,inv_one,one_mul]
  rw [E] at w
  change σ^[2^(p+n)*(u*v)] x = x
  rw [show 2^(p+n)*(u*v) = 2^p*u*(2^n*v) by rw [pow_add]; ring,iterate_mul]
  exact w

theorem act_multiple {t b : ℕ} (h : actMat (σ^t) A = A) (d : t ∣ b) :
    actMat (σ^b) A = A := by
  obtain ⟨j,rfl⟩ := d
  rw [pow_mul]
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',act_mul,ih,h]

def Regular (p : ℕ) (U : Unitary V) :=
  ∀ r : ℕ, p ≤ r → ∀ σ : RingAut ℂ, σ Complex.I = Complex.I →
    (∀ z : ℂ, z^(2^r) = 1 → σ z = z^5) →
    ∃ a : ℕ, Odd a ∧ actMat (σ^(2^p*a)) U.val = U.val

variable {U W : Unitary V}

theorem Stable.regular (h : Stable p U) : Regular p U :=
  fun r l σ hi f => ⟨1,odd_one,by rw [mul_one,h r l σ hi f]⟩

theorem Regular.mul (h : Regular p U) (t : Regular p W) : Regular p (U*W) := by
  intro r l σ hi f
  obtain ⟨a,ha,e⟩ := h r l σ hi f
  obtain ⟨b,hb,g⟩ := t r l σ hi f
  refine ⟨a*b,ha.mul hb,?_⟩
  rw [val_mul,map_mul]
  rw [act_multiple e (b := 2^p*(a*b)) (by rw [← mul_assoc]; exact dvd_mul_right _ _),
    act_multiple g (b := 2^p*(a*b)) (by rw [mul_comm a,← mul_assoc]; exact dvd_mul_right _ _)]

theorem Regular.inv (h : Regular p U) : Regular p U⁻¹ := by
  intro r l σ hi f
  obtain ⟨a,ha,e⟩ := h r l σ hi f
  refine ⟨a,ha,?_⟩
  apply (val_unit U).mul_right_cancel
  rw [val_cancel]
  conv_lhs => rhs; rw [← e]
  rw [← map_mul,val_cancel,map_one]

theorem regular_pauli [AddCommGroup V] (p : ℕ) {P : Unitary V} (h : P ∈ Paulis V) :
    Regular p P := (stable_pauli _ h).regular

end
end PauliPeriod
