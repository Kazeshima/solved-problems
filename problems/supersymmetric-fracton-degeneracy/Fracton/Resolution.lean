import Fracton.Choose
import Fracton.Reflection
import Fracton.Sectors
import Fracton.Endpoint

/-! A concrete homology model of a path with both endpoint operators. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem conjugate_rank (q a b : V →ₗ[ℂ] V) (e : V ≃ₗ[ℂ] V)
    (hq : ∀ x, e (q x) = q (e x)) (ha : ∀ x, e (a x) = b (e x)) :
    onCycles q a = onCycles q b := by
  let f := e.toLinearMap
  have he : f.comp a = b.comp f := LinearMap.ext ha
  have hk : (ker q).map f = ker q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change q (e y) = 0
      rw [← hq,mem_ker.mp hy,map_zero]
    · intro hx
      obtain ⟨y,rfl⟩ := e.surjective x
      exact ⟨y,mem_ker.mpr (e.injective (by rw [hq,mem_ker.mp hx,map_zero])),rfl⟩
  have hr : (range q).map f = range q := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨e y,(hq y).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨q z,⟨_,rfl⟩,hq z⟩
  have hd := dim_map_inj ((ker q).map a ⊔ range q) f e.injective
  rw [Submodule.map_sup,← Submodule.map_comp,he,Submodule.map_comp,hk,hr] at hd
  unfold onCycles
  rw [hd]

structure Resolution (P : Path) where
  H : Type
  [add : AddCommGroup H]
  [mod : Module ℂ H]
  [finite : FiniteDimensional ℂ H]
  π : P.V →ₗ[ℂ] H
  A : H →ₗ[ℂ] H
  B : H →ₗ[ℂ] H
  model : Model P.q π
  left : Induces P.q π P.a A
  right : Induces P.q π P.b B

attribute [instance] Resolution.add Resolution.mod Resolution.finite

namespace Resolution

variable {P : Path}

def stats (M : Resolution P) := profile M.A M.B

theorem symmetry (M : Resolution P) (h : P.Valid) (e : Path.Iso P P.flip) :
    rk M.A = rk M.B := by
  rw [← M.model.on_cycles M.left h.a_cycles, ← M.model.on_cycles M.right h.b_cycles]
  exact conjugate_rank P.q P.a P.b e.e e.q e.a

theorem close_count (M : Resolution P) (h : P.Valid) : count P.close = M.stats.close := by
  change count (cone P.q (P.a.comp P.b)) = 2 * (size M.H - rk (M.A.comp M.B))
  rw [count_cone, M.model.dimension,
    M.model.on_cycles (M.left.comp M.right h.b_cycles)
      (fun x hx => h.a_cycles _ (h.b_cycles x hx))]

variable [FiniteDimensional ℂ V]

def initial {q : V →ₗ[ℂ] V} {H : Type} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {π : V →ₗ[ℂ] H} (m : Model q π) : Resolution (Path.start q) where
  H := H × H
  π := π.prodMap π
  A := (LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H)
  B := (LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H)
  model := m.prod m.neg
  left := by rintro ⟨x,y⟩ _; simp [Path.start]
  right := by rintro ⟨x,y⟩ _; simp [Path.start]

theorem initial_stats {q : V →ₗ[ℂ] V} {H : Type} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {π : V →ₗ[ℂ] H} (m : Model q π) :
    (initial m).stats = ⟨2*count q,count q,2*count q,0⟩ := by
  let a := (LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H)
  have he : range a = ker a := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨u,v⟩,h⟩
      rw [← h]
      rfl
    · intro h
      have hx : x = 0 := (Prod.mk.inj (mem_ker.mp h)).2
      exact ⟨(y,0),Prod.ext hx.symm rfl⟩
  have ha : size (H × H) = 2*count q := by
    rw [size_prod,m.dimension]
    ring
  have hb : a.comp a = 0 := LinearMap.ext (fun _ => rfl)
  have hc := rank_null a
  unfold rk at hc
  rw [he,ha] at hc
  change profile a a = _
  unfold profile rk
  rw [hb,LinearMap.range_zero,dim_bot,he,ha,inf_idem]
  congr 1
  omega

end Resolution
end Fracton
