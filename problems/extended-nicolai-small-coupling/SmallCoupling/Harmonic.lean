import Fracton.Hodge
import Fracton.Representatives

/-! Harmonic representatives and the first induced differential. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {q a : End ℂ V}

abbrev harmonics (q : End ℂ V) : Submodule ℂ V := LinearMap.ker (q + adjoint q)

abbrev takeClass (q : End ℂ V) := (harmonics q).orthogonalProjection.toLinearMap

abbrev compress (q a : End ℂ V) :=
  (takeClass q).comp (a.comp (harmonics q).subtype)

theorem harmonics_eq (nil : ∀ x, q (q x) = 0) :
    harmonics q = LinearMap.ker (hamiltonian q) := by
  have t : q.comp q = 0 := LinearMap.ext nil
  have s : (adjoint q).comp (adjoint q) = 0 := by
    rw [← adjoint_comp,t,map_zero]
  have e : (q + adjoint q).comp (q + adjoint q) = hamiltonian q := by
    rw [add_comp,comp_add,comp_add,t,s,zero_add,add_zero,add_comm]
    rfl
  ext x
  constructor
  · intro hx
    rw [← e,mem_ker,comp_apply,mem_ker.mp hx,map_zero]
  intro hx
  rw [hamiltonian_kernel] at hx
  rw [mem_ker,add_apply,mem_ker.mp hx.1,mem_ker.mp hx.2,add_zero]

theorem harmonics_inf (nil : ∀ x, q (q x) = 0) :
    harmonics q = LinearMap.ker q ⊓ (LinearMap.range q)ᗮ := by
  rw [harmonics_eq nil,hamiltonian_kernel,Fracton.ker_adjoint]

theorem harmonics_nil (nil : ∀ x, q (q x) = 0) (v : harmonics q) : q v = 0 := by
  have d : harmonics q ≤ LinearMap.ker q := (harmonics_inf nil).le.trans inf_le_left
  exact d v.property

theorem projection_self (v : harmonics q) : takeClass q v = v :=
  orthogonalProjection_mem_subspace_eq_self v

theorem harmonic_model (nil : ∀ x, q (q x) = 0) : Model q (takeClass q) := by
  have b : ∀ x, takeClass q (q x) = 0 := by
    intro x
    apply orthogonalProjection_eq_zero_iff.mpr
    rw [mem_orthogonal']
    intro y hy
    rw [harmonics_inf nil] at hy
    exact (mem_orthogonal _ _).mp hy.2 _ ⟨x,rfl⟩
  refine ⟨nil,b,?_,fun v => ⟨v,harmonics_nil nil v,projection_self v⟩⟩
  intro x hx ex
  obtain ⟨_,⟨u,rfl⟩,y,hy,rfl⟩ := (LinearMap.range q).exists_add_mem_mem_orthogonal x
  rw [map_add,nil,zero_add] at hx
  rw [map_add,b,zero_add] at ex
  have hy' : y ∈ harmonics q := by rw [harmonics_inf nil]; exact ⟨hx,hy⟩
  have h := (projection_self (q := q) ⟨y,hy'⟩).symm.trans ex
  have z : y = 0 := congrArg Subtype.val h
  exact ⟨u,by rw [z,add_zero]⟩

theorem compressed_induced (nil : ∀ x, q (q x) = 0)
    (anti : ∀ x, a (q x) = -q (a x)) : Induces q (takeClass q) a (compress q a) := by
  have m := harmonic_model nil
  intro x hx
  obtain ⟨y,e⟩ := m.zero_class (((takeClass q x):V) - x)
    (by rw [map_sub,harmonics_nil nil,hx,sub_self])
    (by rw [map_sub,projection_self,sub_self])
  have t := congrArg (takeClass q) (anti y)
  rw [e,map_sub,map_sub,map_neg,m.boundary,neg_zero,sub_eq_zero] at t
  exact t

theorem compressed_nil (nil : ∀ x, q (q x) = 0)
    (anti : ∀ x, a (q x) = -q (a x)) (nil' : ∀ x, a (a x) = 0) (v : harmonics q) :
    compress q a (compress q a v) = 0 := by
  have z : q (a v) = 0 := by simpa [harmonics_nil nil v] using (anti v).symm
  change compress q a (takeClass q (a v)) = 0
  rw [compressed_induced nil anti _ z,nil',map_zero]

theorem class_adjoint : adjoint (takeClass q) = (harmonics q).subtype := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left]
  exact (inner_orthogonalProjection_eq_of_mem_left (harmonics q) x y)

theorem compressed_adjoint : adjoint (compress q a) = compress q (adjoint a) := by
  have e : adjoint (harmonics q).subtype = takeClass q := by
    rw [← class_adjoint,adjoint_adjoint]
  rw [compress,adjoint_comp,adjoint_comp,e,class_adjoint,LinearMap.comp_assoc]

end SmallCoupling.Graded
