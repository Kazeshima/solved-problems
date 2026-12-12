import Fracton.Block
import Fracton.Endpoint

/-!
For a sum R of disjoint pair annihilators the double commutator closes.
This gives the dimension of ker R ∩ ker R† from two ordinary nullities.
-/

noncomputable section
namespace Fracton.Cube
open Module LinearMap Submodule Block

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def singlets (R : Op V) : Submodule ℂ V := ker R ⊓ ker (adjoint R)

def Relation (R : Op V) : Prop := ∀ v, R (R (adjoint R v)) =
  R (adjoint R (R v)) + R (adjoint R (R v)) - R v - R v - adjoint R (R (R v))

theorem common_dimension {R : Op V} (h : Relation R) :
    dim (singlets R) = 2*dim (ker R) - dim (ker (R^2)) := by
  let L := ker R ⊓ range R
  let T := R.comp (adjoint R)
  have he : (ker (R^2)).map R = L := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,⟨y,rfl⟩⟩
    · rintro ⟨hx,⟨y,rfl⟩⟩
      exact ⟨y,hx,rfl⟩
  have hk : ker R ≤ ker (R^2) := by
    intro x hx
    change R (R x) = 0
    rw [mem_ker.mp hx,map_zero]
  have hl := dim_map (ker (R^2)) R
  rw [he,inf_eq_right.mpr hk] at hl
  have hT : ker T = ker (adjoint R) := by
    ext x
    constructor
    · intro hx
      apply mem_ker.mpr
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [adjoint_inner_left,show R (adjoint R x) = 0 from hx,inner_zero_right]
    · intro hx
      change R (adjoint R x) = 0
      rw [mem_ker.mp hx,map_zero]
  have hi : (ker R).map T ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,⟨adjoint R x,rfl⟩⟩
    change R (R (adjoint R x)) = 0
    rw [h]
    simp [mem_ker.mp hx]
  have hm := dim_mono _ _ hi
  have hd := dim_map (ker R) T
  rw [hT] at hd
  have hz : singlets R ⊓ L = ⊥ := by
    apply bot_unique
    intro x hx
    have e : x ∈ ker (adjoint R) := hx.1.2
    rw [ker_adjoint,mem_orthogonal] at e
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (e _ hx.2.2)
  have hu : singlets R ⊔ L ≤ ker R := sup_le inf_le_left inf_le_left
  have hd' := dim_mono _ _ hu
  have hs := dim_sum (singlets R) L
  rw [hz,dim_bot] at hs
  change _ + dim (singlets R) = _ at hd
  omega

/-- Pair ordering is chosen so that a filled pair is lowered with coefficient +1. -/
def addPair (R : Op V) : Op (Quad V) where
  toFun := fun x => quad (R x.fst.fst + x.snd.snd) (R x.fst.snd) (R x.snd.fst) (R x.snd.snd)
  map_add' := by intro x y; apply quad_ext <;> simp [quad,add_comm,add_assoc,add_left_comm]
  map_smul' := by intro c x; apply quad_ext <;> simp [quad,smul_add]

omit [FiniteDimensional ℂ V] in
theorem addPair_apply (R : Op V) (x : Quad V) : addPair R x =
    quad (R x.fst.fst + x.snd.snd) (R x.fst.snd) (R x.snd.fst) (R x.snd.snd) := rfl

theorem addPair_adj (R : Op V) (x : Quad V) :
    adjoint (addPair R) x = quad (adjoint R x.fst.fst) (adjoint R x.fst.snd)
      (adjoint R x.snd.fst) (adjoint R x.snd.snd + x.fst.fst) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp [addPair_apply,quad,inner_add_left,inner_add_right,adjoint_inner_right]
  ring

theorem Relation.extend {R : Op V} (h : Relation R) : Relation (addPair R) := by
  intro x
  apply quad_ext <;>
    simp [addPair_apply,addPair_adj,quad,h x.fst.fst,h x.fst.snd,h x.snd.fst,h x.snd.snd] <;> abel

theorem base_relation : Relation (0 : Op ℂ) := by intro x; simp

end Fracton.Cube
