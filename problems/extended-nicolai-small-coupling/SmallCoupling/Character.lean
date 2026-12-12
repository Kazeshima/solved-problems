import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Traces on invariant subspaces via algebraic projections. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Keeps (G : End ℂ V) (S : Submodule ℂ V) := ∀ v ∈ S, G v ∈ S

def Homog (G : End ℂ V) (F : End ℂ W) (f : V →ₗ[ℂ] W) (z : ℂ) :=
  ∀ v, F (f v) = z • f (G v)

variable {G : End ℂ V} {F : End ℂ W} {S T : Submodule ℂ V}
  {f : V →ₗ[ℂ] W} {z : ℂ}

theorem Keeps.inf (a : Keeps G S) (b : Keeps G T) : Keeps G (S ⊓ T) :=
  fun x h => ⟨a x h.1,b x h.2⟩

theorem Keeps.sup (a : Keeps G S) (b : Keeps G T) : Keeps G (S ⊔ T) := by
  intro x hx
  obtain ⟨u,i,v,j,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,a u i,_,b v j,rfl⟩

theorem Homog.image (h : Homog G F f z) (s : Keeps G S) : Keeps F (S.map f) := by
  rintro _ ⟨y,hy,rfl⟩
  rw [h]
  exact Submodule.smul_mem _ _ ⟨_,s _ hy,rfl⟩

theorem Homog.range (h : Homog G F f z) : Keeps F (LinearMap.range f) := by
  rintro _ ⟨x,rfl⟩
  rw [h]
  exact Submodule.smul_mem _ _ ⟨_,rfl⟩

theorem Homog.ker (h : Homog G F f z) (hz : z ≠ 0) : Keeps G (LinearMap.ker f) := by
  intro x hx
  have t := h x
  rw [mem_ker.mp hx,map_zero] at t
  exact mem_ker.mpr ((smul_eq_zero.mp t.symm).resolve_left hz)

theorem Keeps.top (G : End ℂ V) : Keeps G ⊤ := fun _ _ => mem_top
theorem Keeps.bot (G : End ℂ V) : Keeps G ⊥ := by simp [Keeps]

def Proj (S : Submodule ℂ V) (p : End ℂ V) :=
  (∀ x, p x ∈ S) ∧ (∀ x ∈ S, p x = x)

theorem projection_exists (S : Submodule ℂ V) : ∃ p, Proj S p := by
  obtain ⟨f,h⟩ := (LinearMap.id : S →ₗ[ℂ] S).exists_extend
  refine ⟨S.subtype.comp f,fun x => (f x).property,?_⟩
  intro x hx
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x,hx⟩)

def proj (S : Submodule ℂ V) := Classical.choose (projection_exists S)
theorem proj_spec (S : Submodule ℂ V) : Proj S (proj S) :=
  Classical.choose_spec (projection_exists S)

/-- On a preserved subspace this is the trace of the restriction. -/
def chi (G : End ℂ V) (S : Submodule ℂ V) := trace ℂ V (G.comp (proj S))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem chi_proj (h : Keeps G S) {p : End ℂ V} (hp : Proj S p) :
    chi G S = trace ℂ V (G.comp p) := by
  have e : (proj S).comp (G.comp p) = G.comp p :=
    LinearMap.ext fun x => (proj_spec S).2 _ (h _ (hp.1 x))
  have d : p.comp (proj S) = proj S := LinearMap.ext fun x => hp.2 _ ((proj_spec S).1 x)
  rw [chi,← e,trace_comp_comm' (G.comp p) (proj S),LinearMap.comp_assoc,d]

theorem chi_top (G : End ℂ V) : chi G ⊤ = trace ℂ V G := by
  rw [chi_proj (Keeps.top G) (p := LinearMap.id) ⟨fun _ => mem_top,fun _ _ => rfl⟩,
    LinearMap.comp_id]

theorem chi_bot (G : End ℂ V) : chi G ⊥ = 0 := by
  rw [chi_proj (Keeps.bot G) (p := 0)
    ⟨fun _ => zero_mem _,fun x hx => (Submodule.mem_bot ℂ).mp hx |>.symm⟩]
  simp

omit [FiniteDimensional ℂ V] in
theorem chi_smul (G : End ℂ V) (S : Submodule ℂ V) (z : ℂ) :
    chi (z • G) S = z * chi G S := by
  rw [chi,chi,LinearMap.smul_comp,map_smul,smul_eq_mul]

omit [FiniteDimensional ℂ V] in
theorem chi_neg (G : End ℂ V) (S : Submodule ℂ V) : chi (-G) S = -chi G S := by
  rw [chi,chi,LinearMap.neg_comp,map_neg]

theorem chi_prod {R : Submodule ℂ W} (s : Keeps G S) (r : Keeps F R) :
    chi (G.prodMap F) (S.prod R) = chi G S + chi F R := by
  have h : Keeps (G.prodMap F) (S.prod R) := fun x hx => ⟨s _ hx.1,r _ hx.2⟩
  have p : Proj (S.prod R) ((proj S).prodMap (proj R)) :=
    ⟨fun x => ⟨(proj_spec S).1 _,(proj_spec R).1 _⟩,
      fun x hx => Prod.ext ((proj_spec S).2 _ hx.1) ((proj_spec R).2 _ hx.2)⟩
  rw [chi_proj h p,chi,chi]
  exact trace_prodMap' (G.comp (proj S)) (F.comp (proj R))

end SmallCoupling.Graded
