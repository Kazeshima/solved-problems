import SmallCoupling.Mirror

/-! Transport of a weighted trace under an isomorphism. Application to reflection. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {q G : End ℂ V} {r F : End ℂ W} {e : V ≃ₗ[ℂ] W} {z : ℂ}

theorem cycles_map (h : Intertwines e q r) :
    (LinearMap.ker q).map e.toLinearMap = LinearMap.ker r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change r (e y) = 0
    rw [← h,mem_ker.mp hy,map_zero]
  · intro hx
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨y,mem_ker.mpr (e.injective (by rw [h,mem_ker.mp hx,map_zero])),rfl⟩

theorem boundaries_map (h : Intertwines e q r) :
    (LinearMap.range q).map e.toLinearMap = LinearMap.range r := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨e y,(h y).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨w,rfl⟩ := e.surjective y
    exact ⟨q w,⟨_,rfl⟩,h w⟩

theorem transfer_disk (h : Intertwines e G F) (d : InDisk F) : InDisk G := by
  intro c hc x hx
  apply e.injective
  rw [map_zero]
  exact d c hc _ (by rw [← h,hx,map_smul])

theorem transfer_weight (i : Intertwines e G F) (h : Intertwines e q r) (d : Homog F F r z) :
    Homog G G q z := by
  intro x
  apply e.injective
  rw [i,h,d,map_smul,h,i]

theorem transfer_trace [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (i : Intertwines e G F) (h : Intertwines e q r) (d : Homog F F r z) (hz : z ≠ 0) :
    homTrace q G = homTrace r F := by
  have t := transfer_weight i h d
  rw [homTrace,homTrace,chi_iso (t.ker hz) e (fun x _ => (i x).symm) (cycles_map h),
    chi_iso t.range e (fun x _ => (i x).symm) (boundaries_map h)]

theorem reflected {P : Path} {G : End ℂ P.V}
    (m : Resolution P) (h : P.Valid) (c : Colored P G z) (hz : z ≠ 0)
    {F : End ℂ m.H} (u : Induces P.q m.π G F)
    {j : Path.Iso P P.flip} (s : Mirror.Respects j G G) :
    chi F (LinearMap.range m.A) = chi F (LinearMap.range m.B) := by
  rw [chi_on_cycles m.model c.q hz u m.left h.a_cycles c.a,
    chi_on_cycles m.model c.q hz u m.right h.b_cycles c.b]
  congr 1
  let f := j.e.toLinearMap
  have he : f.comp P.a = P.b.comp f := LinearMap.ext j.a
  have iw : Intertwines j.e P.q P.q := j.q
  apply chi_iso ((c.a.image (c.q.ker hz)).sup c.q.range) j.e (fun x _ => (s x).symm)
  rw [Submodule.map_sup,← Submodule.map_comp,he,Submodule.map_comp,cycles_map iw,boundaries_map iw]

end SmallCoupling.Graded
