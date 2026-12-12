import SmallCoupling.Grading
import Fracton.Sectors

/-! Grading on the paired sector, including the weight of the inclusion in the exact sequence. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {H : Type} [AddCommGroup H] [Module ℂ H]
  {q b G : End ℂ V} {π : V →ₗ[ℂ] H} {B F : End ℂ H} {z : ℂ}
  {σ : V × V →ₗ[ℂ] W} {i : H →ₗ[ℂ] W} {p : W →ₗ[ℂ] H} {J : End ℂ W}

theorem weight_pair (h : Homog G G q z) (v : Homog G G b (-1)) :
    Homog (twin (-z) G) (twin (-z) G) (pairCone q b) z := by
  rintro ⟨x,y⟩
  simp [twin,h _,v _,smul_add,add_comm]

theorem weight_diag (z : ℂ) (v : Homog G G b (-1)) :
    Homog (twin (-z) G) (twin (-z) G) (b.prodMap b) (-1) := by
  rintro ⟨x,y⟩
  simp [twin,v _]

theorem weight_maps (d : Diagram q b π σ B i p)
    (h : Homog G G q z) (v : Homog G G b (-1)) (hz : z ≠ 0)
    (u : Induces q π G F) (w : Induces (pairCone q b) σ (twin (-z) G) J) :
    Homog F J i (-z) ∧ Homog J F p 1 := by
  constructor
  · intro x
    obtain ⟨y,hy,rfl⟩ := d.old.representative x
    have hc : pairCone q b (0,y) = 0 := by simp [hy]
    rw [d.inclusion _ hy,w _ hc,u _ hy,d.inclusion _ (h.ker hz _ hy)]
    have t : twin (-z) G (0,y) = -z • ((0,G y) : V × V) := by simp [twin]
    rw [t,map_smul]
  · intro a
    obtain ⟨⟨x,y⟩,hc,rfl⟩ := d.pair.representative a
    have hx : q x = 0 := (Prod.mk.inj hc).1
    have hy : b x + q y = 0 := (Prod.mk.inj hc).2
    have t : pairCone q b (G x,-z • G y) = 0 := (weight_pair h v).ker hz _ hc
    rw [d.projection x y hx hy,u _ hx,w _ hc,one_smul]
    exact (d.projection _ _ (Prod.mk.inj t).1 (Prod.mk.inj t).2).symm

theorem weighted_sectors (u : Induces q π G F)
    (w : Induces (pairCone q b) σ (twin (-z) G) J) :
    Induces (extendQ q b) (sectors π σ) (along z G) (triple z F J) := by
  rintro ⟨x,y,a,c⟩ h
  have hx : q x = 0 := neg_eq_zero.mp (Prod.mk.inj h).1
  have hy : q y = 0 := neg_eq_zero.mp (Prod.mk.inj (Prod.mk.inj h).2).1
  have hc : pairCone q b (a,c) = 0 := (Prod.mk.inj (Prod.mk.inj h).2).2
  simp [along,triple,u _ hx,u _ hy,w _ hc,twin]

end SmallCoupling.Graded
