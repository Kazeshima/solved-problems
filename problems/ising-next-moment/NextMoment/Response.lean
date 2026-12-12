import NextMoment.Assignments

/-! Polynomial partition and the numerator at a single specified site. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {I : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  {x : I} {T R : Finset A} {i : A} {f : A → I}

namespace Gas
variable (M : Gas (V × I)) (b : V × I → ℝ)

def Z := M.part b Prod.fst univ

def N (a : V) (x : I) := C (b (a,x)) * M.Z (M.pin b (a,x))

theorem pderiv_Z (v : V) : pderiv v (M.Z b) = ∑ t : I, M.N b v t := by
  rw [Z,part_deriv,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro t _
  simp [N,Z]

def site (f : A → I) (i : A) := (l i,f i)

theorem jet_Z (x : I) (T : Finset A) :
    jet l (M.Z b) T =
      ∑ f ∈ assignments x T, M.activity b (site l f) T := by
  induction T using Finset.induction_on generalizing b with
  | empty => simp [Z,constant_part,activity,weight]
  | insert i T hi ih =>
    rw [jet_insert _ _ hi,pderiv_Z,jet_sum,assign_insert x hi]
    apply sum_congr rfl
    intro a _
    rw [N,jet_C_mul,ih,mul_sum]
    apply sum_congr rfl
    intro f _
    rw [activity_insert _ _ _ hi]
    have he : site l (Function.update f i a) i = (l i,a) := by simp [site]
    rw [he]
    congr 1
    apply M.activity_congr
    intro j hj
    simp [site,Function.update_apply,ne_of_mem_of_not_mem hj hi]

theorem jet_N (x : I) (hi : i ∉ T) :
    jet l (M.N b (l i) x) T =
      ∑ f ∈ assignments x T, M.activity b (site l f) (insert i T) := by
  rw [N,jet_C_mul,jet_Z _ _ _ x,mul_sum]
  apply sum_congr rfl
  intro f hf
  rw [activity_insert _ _ _ hi]
  have he : site l f i = (l i,x) := by simp [site,mem_assignments.mp hf i hi]
  rw [he]

end Gas
end
end NextMoment
