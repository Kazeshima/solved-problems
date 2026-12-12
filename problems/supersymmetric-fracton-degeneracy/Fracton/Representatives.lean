import Fracton.Cone

/-!
Computing with homology via representatives.
A linear map π gives the class of any cycle. Its values off the cycles are irrelevant.
One can extend the usual cycle quotient map to the entire space by choosing a complement.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V H W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W]

structure Model (q : V →ₗ[ℂ] V) (π : V →ₗ[ℂ] H) : Prop where
  nil : ∀ x, q (q x) = 0
  boundary : ∀ x, π (q x) = 0
  zero_class : ∀ x, q x = 0 → π x = 0 → ∃ y, q y = x
  representative : ∀ h, ∃ x, q x = 0 ∧ π x = h

def Induces (q : V →ₗ[ℂ] V) (π : V →ₗ[ℂ] H) (a : V →ₗ[ℂ] V)
    (A : H →ₗ[ℂ] H) : Prop := ∀ x, q x = 0 → A (π x) = π (a x)

variable {q a b : V →ₗ[ℂ] V} {π : V →ₗ[ℂ] H} {A B : H →ₗ[ℂ] H}

theorem Model.ker_ident (m : Model q π) : ker q ⊓ ker π = range q := by
  ext x
  constructor
  · intro hx
    exact m.zero_class x hx.1 hx.2
  · rintro ⟨z,rfl⟩
    exact ⟨m.nil z,m.boundary z⟩

theorem Model.cycle_image (m : Model q π) : (ker q).map π = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,h,e⟩ := m.representative x
  exact ⟨y,h,e⟩

theorem Induces.comp (ma : Induces q π a A) (mb : Induces q π b B)
    (hb : ∀ x, q x = 0 → q (b x) = 0) : Induces q π (a.comp b) (A.comp B) := by
  intro x hx
  rw [comp_apply,comp_apply,mb x hx,ma _ (hb _ hx)]

theorem Model.on_cycles [FiniteDimensional ℂ V] (m : Model q π) (ia : Induces q π a A)
    (ha : ∀ x, q x = 0 → q (a x) = 0) : onCycles q a = rk A := by
  let S := (ker q).map a ⊔ range q
  have he : S.map π = range A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨_,⟨z,hz,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := mem_sup.mp hy
      exact ⟨π z, by rw [map_add, m.boundary, add_zero, ia z hz]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,hz,rfl⟩ := m.representative x
      exact ⟨a z, mem_sup_left ⟨z,hz,rfl⟩,(ia z hz).symm⟩
  have hs : S ≤ ker q := by
    apply sup_le
    · rintro _ ⟨z,hz,rfl⟩
      exact ha z hz
    · rintro _ ⟨z,rfl⟩
      exact m.nil z
  have hk : S ⊓ ker π = range q := by
    apply le_antisymm
    · exact (inf_le_inf_right _ hs).trans_eq m.ker_ident
    · refine le_inf le_sup_right ?_
      rintro _ ⟨z,rfl⟩
      exact m.boundary z
  have h := dim_map S π
  rw [he,hk] at h
  change dim S - dim (range q) = dim (range A)
  omega

theorem Model.dimension [FiniteDimensional ℂ V] (m : Model q π) : size H = count q := by
  have h := dim_map (ker q) π
  have ht : dim (⊤ : Submodule ℂ H) = size H := by simp [dim,size]
  rw [m.ker_ident,m.cycle_image,ht] at h
  have hq := rank_null q
  unfold count rk at *
  omega

/-- Adding an edge and a vertex gives this block on the sectors containing
neither new generator or both. The new pair has even parity. -/
def pairCone (q b : V →ₗ[ℂ] V) : (V × V) →ₗ[ℂ] (V × V) :=
  (q.comp (LinearMap.fst ℂ V V)).prod
    (b.comp (LinearMap.fst ℂ V V) + q.comp (LinearMap.snd ℂ V V))

@[simp] theorem pairCone_apply (x y : V) :
    pairCone q b (x,y) = (q x, b x + q y) := rfl

theorem pairCone_square (hq : ∀ x, q (q x) = 0) (hb : ∀ x, b (q x) = -q (b x))
    (z : V × V) : pairCone q b (pairCone q b z) = 0 := by
  obtain ⟨x,y⟩ := z
  simp [hq,hb]

structure Diagram (q b : V →ₗ[ℂ] V) (π : V →ₗ[ℂ] H) (σ : V × V →ₗ[ℂ] W)
    (B : H →ₗ[ℂ] H) (i : H →ₗ[ℂ] W) (p : W →ₗ[ℂ] H) : Prop where
  old : Model q π
  pair : Model (pairCone q b) σ
  anticomm : ∀ x, b (q x) = -q (b x)
  induced : Induces q π b B
  inclusion : ∀ y, q y = 0 → i (π y) = σ (0,y)
  projection : ∀ x y, q x = 0 → b x + q y = 0 → p (σ (x,y)) = π x

variable {σ : V × V →ₗ[ℂ] W} {i : H →ₗ[ℂ] W} {p : W →ₗ[ℂ] H}

namespace Diagram
variable (d : Diagram q b π σ B i p)
include d

theorem cycles (x : V) (h : q x = 0) : q (b x) = 0 := by
  have he := d.anticomm x
  simpa [h] using he.symm

theorem exact_left : ker i = range B := by
  ext h
  constructor
  · intro hh
    obtain ⟨x,hx,rfl⟩ := d.old.representative h
    have hc : pairCone q b (0,x) = 0 := by simp [hx]
    have hz : σ (0,x) = 0 := (d.inclusion _ hx).symm.trans hh
    obtain ⟨⟨u,v⟩,he⟩ := d.pair.zero_class _ hc hz
    have hu : q u = 0 := (Prod.mk.inj he).1
    have hv : b u + q v = x := (Prod.mk.inj he).2
    refine ⟨π u,?_⟩
    rw [d.induced _ hu, ← hv,map_add,d.old.boundary,add_zero]
  · rintro ⟨h,rfl⟩
    obtain ⟨x,hx,rfl⟩ := d.old.representative h
    rw [mem_ker,d.induced _ hx,d.inclusion _ (d.cycles _ hx)]
    simpa [hx] using d.pair.boundary (x,0)

theorem exact_middle : ker p = range i := by
  ext w
  constructor
  · intro hw
    obtain ⟨⟨x,y⟩,h,rfl⟩ := d.pair.representative w
    have hx : q x = 0 := (Prod.mk.inj h).1
    have hy : b x + q y = 0 := (Prod.mk.inj h).2
    have he : π x = 0 := (d.projection x y hx hy).symm.trans hw
    obtain ⟨z,rfl⟩ := d.old.zero_class x hx he
    have hc : q (y-b z) = 0 := by
      rw [map_sub]
      rw [d.anticomm,neg_add_eq_zero] at hy
      rw [hy,sub_self]
    refine ⟨π (y-b z),?_⟩
    have e : (0,y-b z) = (q z,y) - pairCone q b (z,0) := by
      ext <;> simp
    rw [d.inclusion _ hc,e,map_sub,d.pair.boundary,sub_zero]
  · rintro ⟨h,rfl⟩
    obtain ⟨x,hx,rfl⟩ := d.old.representative h
    rw [mem_ker,d.inclusion _ hx,d.projection _ _ (by simp) (by simp [hx]),map_zero]

theorem exact_right : range p = ker B := by
  ext h
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨⟨x,y⟩,hc,rfl⟩ := d.pair.representative w
    have hx : q x = 0 := (Prod.mk.inj hc).1
    have hy : b x + q y = 0 := (Prod.mk.inj hc).2
    rw [mem_ker,d.projection _ _ hx hy,d.induced _ hx,
      eq_neg_of_add_eq_zero_left hy,map_neg,d.old.boundary,neg_zero]
  · intro hh
    obtain ⟨x,hx,rfl⟩ := d.old.representative h
    have he : π (b x) = 0 := (d.induced _ hx).symm.trans hh
    obtain ⟨y,hy⟩ := d.old.zero_class _ (d.cycles _ hx) he
    exact ⟨σ (x,-y),d.projection _ _ hx (by simp [hy])⟩

/-- The old left endpoint acts on each component of the paired sector. -/
theorem natural {C : W →ₗ[ℂ] W}
    (ia : Induces q π a A) (ha : ∀ x, q x = 0 → q (a x) = 0)
    (ic : Induces (pairCone q b) σ (a.prodMap a) C)
    (hc : ∀ z, pairCone q b z = 0 → pairCone q b (a.prodMap a z) = 0) :
    (range i).map C = (range A).map i ∧ (range C).map p = (ker B).map A := by
  have he : C.comp i = i.comp A := by
    ext h
    obtain ⟨x,hx,rfl⟩ := d.old.representative h
    rw [comp_apply,comp_apply,d.inclusion x hx,ic (0,x) (by simp [hx]),ia x hx,
        d.inclusion _ (ha x hx)]
    simp
  have hp : p.comp C = A.comp p := by
    ext w
    obtain ⟨⟨x,y⟩,hz,rfl⟩ := d.pair.representative w
    have hx : q x = 0 := (Prod.mk.inj hz).1
    have hy : b x + q y = 0 := (Prod.mk.inj hz).2
    have hy' : b (a x) + q (a y) = 0 := (Prod.mk.inj (hc _ hz)).2
    rw [comp_apply,comp_apply,ic _ hz,d.projection _ _ hx hy,ia x hx]
    exact d.projection _ _ (ha x hx) hy'
  rw [← range_comp,← range_comp,← range_comp,he,hp,range_comp p A,d.exact_right]
  exact ⟨rfl,rfl⟩

end Diagram
end Fracton
