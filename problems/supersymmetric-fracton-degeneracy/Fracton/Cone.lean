import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The common operation in the chain recursion and the transverse comparisons.
Integer dimensions are convenient because the rank identities use subtraction.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V W U : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

def size (V : Type*) [AddCommGroup V] [Module ℂ V] : ℤ := finrank ℂ V

def dim (S : Submodule ℂ V) : ℤ := size S

def rk (q : V →ₗ[ℂ] W) : ℤ := dim (range q)

/-- Dimension of the homology for a square-zero endomorphism. -/
def count (q : V →ₗ[ℂ] V) : ℤ := size V - 2 * rk q

/-- Dimension of the image induced on homology (for a chain map). -/
def onCycles (q t : V →ₗ[ℂ] V) : ℤ :=
  dim ((ker q).map t ⊔ range q) - rk q

variable [FiniteDimensional ℂ V]

theorem rank_null (q : V →ₗ[ℂ] W) : rk q + dim (ker q) = size V := by
  unfold rk dim size
  exact_mod_cast q.finrank_range_add_finrank_ker

omit [FiniteDimensional ℂ V] in
theorem dim_map_inj (S : Submodule ℂ V) (q : V →ₗ[ℂ] W) (h : Function.Injective q) :
    dim (S.map q) = dim S := by
  have he : range (q.comp S.subtype) = S.map q := by rw [range_comp, range_subtype]
  rw [← he]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (finrank_range_of_inj (f := q.comp S.subtype) (h.comp S.subtype_injective))

theorem dim_map (S : Submodule ℂ V) (q : V →ₗ[ℂ] W) :
    dim (S.map q) + dim (S ⊓ ker q) = dim S := by
  let f := q.comp S.subtype
  have he : (ker f).map S.subtype = S ⊓ ker q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have hi := dim_map_inj (ker f) S.subtype S.subtype_injective
  rw [he] at hi
  rw [hi]
  have hc : S.map q = range f := by
    unfold f
    rw [range_comp,range_subtype]
  rw [hc]
  exact rank_null f

/-- A direct-sum dimension computation from the two projections. -/
theorem dim_prod [FiniteDimensional ℂ W] (S : Submodule ℂ V) (T : Submodule ℂ W) :
    dim (S.prod T) = dim S + dim T := by
  let e : (S × T) ≃ₗ[ℂ] S.prod T :=
    { toFun := fun x => ⟨(x.1,x.2),x.1.property,x.2.property⟩
      invFun := fun y => (⟨y.val.1,y.property.1⟩,⟨y.val.2,y.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold dim size
  rw [← e.finrank_eq, finrank_prod, Nat.cast_add]

theorem size_prod [FiniteDimensional ℂ W] : size (V × W) = size V + size W := by
  unfold size
  rw [finrank_prod, Nat.cast_add]

theorem dim_mono (S T : Submodule ℂ V) (h : S ≤ T) : dim S ≤ dim T := by
  exact Int.ofNat_le.mpr (Submodule.finrank_mono h)

theorem dim_sum (S T : Submodule ℂ V) :
    dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T := by
  unfold dim size
  exact_mod_cast S.finrank_sup_add_finrank_inf_eq T

/-- With a distinguished exterior generator e, write a vector as x + e∧y.
Multiplication by an odd form then has the block form below. -/
def cone (q t : V →ₗ[ℂ] V) : (V × V) →ₗ[ℂ] (V × V) :=
  (q.comp (LinearMap.fst ℂ V V)).prod
    (t.comp (LinearMap.fst ℂ V V) - q.comp (LinearMap.snd ℂ V V))

omit [FiniteDimensional ℂ V] in
@[simp] theorem cone_apply (q t : V →ₗ[ℂ] V) (x y : V) :
    cone q t (x,y) = (q x, t x - q y) := rfl

omit [FiniteDimensional ℂ V] in
theorem cone_square (q t : V →ₗ[ℂ] V) (h : ∀ x, q (q x) = 0)
    (comm : ∀ x, t (q x) = q (t x)) (z : V × V) : cone q t (cone q t z) = 0 := by
  obtain ⟨x,y⟩ := z
  simp [h,comm]

theorem rank_cone (q t : V →ₗ[ℂ] V) :
    rk (cone q t) = rk q + dim ((ker q).map t ⊔ range q) := by
  let A := range (cone q t)
  let p := LinearMap.fst ℂ V V
  let j := LinearMap.inr ℂ V V
  let S := (ker q).map t ⊔ range q
  have hp : A.map p = range q := by
    ext x
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨z.1,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,⟨(z,0),rfl⟩,rfl⟩
  have hj : A ⊓ ker p = S.map j := by
    ext x
    constructor
    · rintro ⟨⟨⟨z,w⟩,rfl⟩,he⟩
      change q z = 0 at he
      refine ⟨t z - q w, Submodule.mem_sup.mpr ?_,?_⟩
      · exact ⟨_,⟨z,mem_ker.mpr he,rfl⟩,_,⟨-w,map_neg q w⟩,sub_eq_add_neg _ _ |>.symm⟩
      · simp [j,he]
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,⟨z,hz,rfl⟩,b,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨⟨(z,-w),?_⟩,rfl⟩
      simp [j,mem_ker.mp hz]
  have h := dim_map A p
  rw [hp,hj,dim_map_inj S j LinearMap.inr_injective] at h
  exact h.symm

theorem count_cone (q t : V →ₗ[ℂ] V) :
    count (cone q t) = 2 * (count q - onCycles q t) := by
  unfold count onCycles
  rw [rank_cone,size_prod]
  ring

/-- Erasing a mode keeps its two-dimensional Fock space as a spectator.
The ground-state count can only increase. -/
theorem delete_mode (q t : V →ₗ[ℂ] V) : count (cone q t) ≤ 2 * count q := by
  have h : rk q ≤ dim ((ker q).map t ⊔ range q) :=
    dim_mono _ _ le_sup_right
  rw [count_cone,onCycles]
  linarith

theorem spectator (q : V →ₗ[ℂ] V) : count (cone q 0) = 2 * count q := by
  simp [count_cone,onCycles,rk]

end Fracton
