import Fracton.Cone

/-!
The endpoint update for the open chain. Work on homology vector spaces.
Only ranges, kernels and the two maps from the cone exact sequence enter
the argument, so the choices of signs for odd operators are immaterial.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

structure Profile where
  F : ℤ
  R : ℤ
  J : ℤ
  T : ℤ
  deriving DecidableEq

def Profile.step (z : Profile) : Profile :=
  ⟨4*z.F - 2*z.R, 2*z.F - 2*z.R,
   3*z.F - 4*z.R + z.J - 2*z.T, z.F - z.J⟩

def Profile.close (z : Profile) : ℤ := 2*(z.F-z.T)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- F is the open count, R the rank of the right endpoint, J the sum of
the two overlap dimensions, and T the rank of the endpoint product. -/
def profile (a b : V →ₗ[ℂ] V) : Profile :=
  ⟨size V, rk b, dim (ker a ⊓ ker b) + dim (range a ⊓ range b), rk (a.comp b)⟩

/-- After adjoining the new edge and vertex, the two sectors containing
just one new generator each contribute V. The other sectors together give W.
The inclusion i and projection p fit into the cone exact sequence. -/
structure Extension (a b : V →ₗ[ℂ] V) (c : W →ₗ[ℂ] W)
    (i : V →ₗ[ℂ] W) (p : W →ₗ[ℂ] V)
    (l r : V × V × W →ₗ[ℂ] V × V × W) : Prop where
  old_reflection : rk a = rk b
  new_reflection : rk l = rk r
  anticommutation : (range a).map b = (range b).map a
  exact_left : ker i = range b
  exact_middle : ker p = range i
  exact_right : range p = ker b
  natural_left : (range i).map c = (range a).map i
  natural_right : (range c).map p = (ker b).map a
  left_image : range l = (range a).prod ((range a).prod (range c))
  left_kernel : ker l = (ker a).prod ((ker a).prod (ker c))
  right_image : range r = (⊥ : Submodule ℂ V).prod ((ker b).prod (range i))
  right_kernel : ker r = (range b).prod ((⊤ : Submodule ℂ V).prod (range i))

@[simp] theorem dim_bot : dim (⊥ : Submodule ℂ V) = 0 := by simp [dim,size]
@[simp] theorem dim_top : dim (⊤ : Submodule ℂ V) = size V := by simp [dim,size]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Adding one vertex gives the claimed integer transition. -/
theorem Extension.transition {a b : V →ₗ[ℂ] V} {c : W →ₗ[ℂ] W}
    {i : V →ₗ[ℂ] W} {p : W →ₗ[ℂ] V}
    {l r : V × V × W →ₗ[ℂ] V × V × W} (h : Extension a b c i p l r) :
    profile l r = (profile a b).step := by
  have ha := rank_null a
  have hb := rank_null b
  have hi := rank_null i
  have hp := rank_null p
  have hr := h.old_reflection
  have hl := h.new_reflection
  have hrank : rk r = dim (ker b) + rk i := by
    unfold rk
    rw [h.right_image, dim_prod, dim_prod, dim_bot, zero_add]
  have hlrank : rk l = 2 * rk a + rk c := by
    unfold rk
    rw [h.left_image, dim_prod, dim_prod]
    ring
  have hab := dim_map (range b) a
  have hba := dim_map (range a) b
  rw [h.anticommutation] at hba
  have hc := dim_map (range i) c
  rw [h.natural_left] at hc
  have hai := dim_map (range a) i
  rw [h.exact_left] at hai
  have hpc := dim_map (range c) p
  rw [h.natural_right,h.exact_middle] at hpc
  have hbk := dim_map (ker b) a
  rw [inf_comm (ker b)] at hbk
  have hrl := dim_map (range r) l
  have hri : dim (range r ⊓ ker l) =
      dim (ker a ⊓ ker b) + dim (range i ⊓ ker c) := by
    rw [h.right_image,h.left_kernel,prod_inf_prod,prod_inf_prod,
        bot_inf_eq,dim_prod,dim_prod,dim_bot,zero_add,inf_comm (ker b)]
  rw [hri] at hrl
  have hj : dim (ker l ⊓ ker r) + dim (range l ⊓ range r) =
      (dim (range b ⊓ ker a) + (dim (ker a) + dim (range i ⊓ ker c))) +
      (dim (range a ⊓ ker b) + dim (range c ⊓ range i)) := by
    rw [h.left_kernel,h.right_kernel,h.left_image,h.right_image,
      prod_inf_prod,prod_inf_prod,prod_inf_prod,prod_inf_prod,
      inf_top_eq,inf_bot_eq,dim_prod,dim_prod,dim_prod,dim_prod,dim_bot,
      zero_add,inf_comm (ker a),inf_comm (ker c)]
  rw [h.exact_left] at hi
  rw [h.exact_middle] at hp
  unfold rk at *
  rw [h.exact_right] at hp
  unfold profile Profile.step rk
  rw [range_comp, range_comp, size_prod, size_prod]
  dsimp only
  congr 1 <;> omega

end Fracton
