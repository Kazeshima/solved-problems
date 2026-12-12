import Fracton.Representatives
import Fracton.Path

/-! The two endpoint actions after passing to homology by sectors. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V H U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

variable {q a b : V →ₗ[ℂ] V} {π : V →ₗ[ℂ] H} {A B : H →ₗ[ℂ] H}
  {t : U →ₗ[ℂ] U} {ρ : U →ₗ[ℂ] W}
  {σ : V × V →ₗ[ℂ] W} {i : H →ₗ[ℂ] W} {p : W →ₗ[ℂ] H} {C : W →ₗ[ℂ] W}

theorem Model.neg (m : Model q π) : Model (-q) π := by
  constructor
  · intro x
    simp [m.nil]
  · intro x
    simp [m.boundary]
  · intro x hx hz
    obtain ⟨y,hy⟩ := m.zero_class x (by simpa using hx) hz
    exact ⟨-y,by simp [hy]⟩
  · intro h
    obtain ⟨x,hx,e⟩ := m.representative h
    exact ⟨x,by simp [hx],e⟩

theorem Model.prod (m : Model q π) (n : Model t ρ) :
    Model (q.prodMap t) (π.prodMap ρ) := by
  constructor
  · rintro ⟨x,y⟩
    simp [m.nil,n.nil]
  · rintro ⟨x,y⟩
    simp [m.boundary,n.boundary]
  · rintro ⟨x,y⟩ h e
    obtain ⟨u,hu⟩ := m.zero_class x (Prod.mk.inj h).1 (Prod.mk.inj e).1
    obtain ⟨v,hv⟩ := n.zero_class y (Prod.mk.inj h).2 (Prod.mk.inj e).2
    exact ⟨(u,v),Prod.ext hu hv⟩
  · rintro ⟨x,y⟩
    obtain ⟨u,hu,eu⟩ := m.representative x
    obtain ⟨v,hv,ev⟩ := n.representative y
    exact ⟨(u,v),Prod.ext hu hv,Prod.ext eu ev⟩

theorem Model.anti (m : Model q π) (ia : Induces q π a A) (ib : Induces q π b B)
    (ha : ∀ x, q x = 0 → q (a x) = 0) (hb : ∀ x, q x = 0 → q (b x) = 0)
    (hab : ∀ x, a (b x) = -b (a x)) : (range A).map B = (range B).map A := by
  have he : A.comp B = -(B.comp A) := by
    ext h
    obtain ⟨x,hx,rfl⟩ := m.representative h
    rw [comp_apply,neg_apply,comp_apply,ib _ hx,ia _ hx,ia _ (hb _ hx),
      ib _ (ha _ hx),hab,map_neg]
  rw [← range_comp,← range_comp,he,range_neg]

def sectors (π : V →ₗ[ℂ] H) (σ : V × V →ₗ[ℂ] W) :
    PairSpace V →ₗ[ℂ] H × H × W :=
  π.prodMap (π.prodMap σ)

def sectorA (A : H →ₗ[ℂ] H) (C : W →ₗ[ℂ] W) :
    H × H × W →ₗ[ℂ] H × H × W :=
  (-A).prodMap ((-A).prodMap C)

def sectorB (i : H →ₗ[ℂ] W) (p : W →ₗ[ℂ] H) :
    H × H × W →ₗ[ℂ] H × H × W :=
  let t := (LinearMap.snd ℂ H W).comp (LinearMap.snd ℂ H (H × W))
  (0 : H × H × W →ₗ[ℂ] H).prod ((p.comp t).prod (-i.comp (LinearMap.fst ℂ H (H × W))))

@[simp] theorem sectors_apply (x y z w : V) :
    sectors π σ (x,y,z,w) = (π x,π y,σ (z,w)) := rfl

@[simp] theorem sectorA_apply (x y : H) (z : W) :
    sectorA A C (x,y,z) = (-A x,-A y,C z) := rfl

@[simp] theorem sectorB_apply (x y : H) (z : W) :
    sectorB i p (x,y,z) = (0,p z,-i x) := rfl

theorem sectorA_range (A : H →ₗ[ℂ] H) (C : W →ₗ[ℂ] W) :
    range (sectorA A C) = (range A).prod ((range A).prod (range C)) := by
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨u,v,w⟩,h⟩
    rw [sectorA_apply] at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    exact ⟨⟨-u,map_neg _ _⟩,⟨-v,map_neg _ _⟩,⟨w,rfl⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
    exact ⟨(-u,-v,w),by simp only [sectorA_apply,map_neg,neg_neg]; exact Prod.ext hu (Prod.ext hv hw)⟩

theorem sectorA_ker (A : H →ₗ[ℂ] H) (C : W →ₗ[ℂ] W) :
    ker (sectorA A C) = (ker A).prod ((ker A).prod (ker C)) := by
  ext ⟨x,y,z⟩
  simp [mem_ker,Prod.mk_eq_zero]

theorem sectorB_range (i : H →ₗ[ℂ] W) (p : W →ₗ[ℂ] H) :
    range (sectorB i p) = (⊥ : Submodule ℂ H).prod ((range p).prod (range i)) := by
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨u,v,w⟩,h⟩
    rw [sectorB_apply] at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    exact ⟨zero_mem _,⟨w,rfl⟩,⟨-u,map_neg _ _⟩⟩
  · rintro ⟨hx,⟨w,hw⟩,⟨u,hu⟩⟩
    have e : x = 0 := hx
    exact ⟨(-u,0,w),by simp only [sectorB_apply,map_neg,neg_neg]; exact Prod.ext e.symm (Prod.ext hw hu)⟩

theorem sectorB_ker (i : H →ₗ[ℂ] W) (p : W →ₗ[ℂ] H) :
    ker (sectorB i p) = (ker i).prod ((⊤ : Submodule ℂ H).prod (ker p)) := by
  ext ⟨x,y,z⟩
  simp [mem_ker,Prod.mk_eq_zero,and_comm]

namespace Diagram
variable (d : Diagram q b π σ B i p)
include d

theorem sectors_model : Model (extendQ q b) (sectors π σ) :=
  d.old.neg.prod (d.old.neg.prod d.pair)

omit d in
theorem left_induced (ha : Induces q π a A) (hc : Induces (pairCone q b) σ (a.prodMap a) C) :
    Induces (extendQ q b) (sectors π σ) (extendA a) (sectorA A C) := by
  rintro ⟨x,y,z,w⟩ h
  have hx : q x = 0 := neg_eq_zero.mp (Prod.mk.inj h).1
  have hy : q y = 0 := neg_eq_zero.mp (Prod.mk.inj (Prod.mk.inj h).2).1
  have hz : pairCone q b (z,w) = 0 := (Prod.mk.inj (Prod.mk.inj h).2).2
  simp [ha _ hx,ha _ hy,hc _ hz]

theorem right_induced : Induces (extendQ q b) (sectors π σ) extendB (sectorB i p) := by
  rintro ⟨x,y,z,w⟩ h
  have hx : q x = 0 := neg_eq_zero.mp (Prod.mk.inj h).1
  have he : pairCone q b (z,w) = 0 := (Prod.mk.inj (Prod.mk.inj h).2).2
  have hz : q z = 0 := (Prod.mk.inj he).1
  have hw : b z + q w = 0 := (Prod.mk.inj he).2
  rw [sectors_apply, sectorB_apply,extendB_apply,sectors_apply,d.inclusion x hx,
    d.projection _ _ hz hw,map_zero]
  have e : (0,-x) = -((0,x) : V × V) := by simp
  rw [e,map_neg]

end Diagram
end Fracton
