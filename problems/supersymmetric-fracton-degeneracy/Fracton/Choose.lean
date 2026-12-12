import Fracton.Representatives

/-! Existence of all representatives and maps needed in the endpoint calculation. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V H U K : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup K] [Module ℂ K]

abbrev Homology (q : V →ₗ[ℂ] V) := (ker q) ⧸ (range q).comap (ker q).subtype

theorem homology_exists (q : V →ₗ[ℂ] V) (nil : ∀ x, q (q x) = 0) :
    ∃ π : V →ₗ[ℂ] Homology q, Model q π := by
  let S := (range q).comap (ker q).subtype
  obtain ⟨π,e⟩ := S.mkQ.exists_extend
  have he (x : ker q) : π x = S.mkQ x := DFunLike.congr_fun e x
  have hz (x : ker q) : π x = 0 ↔ (x:V) ∈ range q := by
    rw [he, ← mem_ker, ker_mkQ]
    rfl
  refine ⟨π, nil, ?_, ?_, ?_⟩
  · intro x
    exact (hz ⟨q x,nil x⟩).mpr ⟨x,rfl⟩
  · intro x hx h
    exact (hz ⟨x,hx⟩).mp h
  · intro h
    obtain ⟨x,rfl⟩ := S.mkQ_surjective h
    exact ⟨x,x.property,he x⟩

variable {q a b : V →ₗ[ℂ] V} {π : V →ₗ[ℂ] H} {r : U →ₗ[ℂ] U} {ρ : U →ₗ[ℂ] K}

theorem Model.section_exists (m : Model q π) :
    ∃ s : H →ₗ[ℂ] V, (∀ h, q (s h) = 0) ∧ (∀ h, π (s h) = h) := by
  have h : range (π.comp (ker q).subtype) = ⊤ := by
    rw [range_comp, range_subtype, m.cycle_image]
  obtain ⟨s,e⟩ := exists_rightInverse_of_surjective _ h
  exact ⟨(ker q).subtype.comp s, fun x => (s x).property, fun x => DFunLike.congr_fun e x⟩

theorem Model.transport (m : Model q π) (n : Model r ρ) (f : V →ₗ[ℂ] U)
    (bound : ∀ z, ∃ w, r w = f (q z)) :
    ∃ F : H →ₗ[ℂ] K, ∀ x, q x = 0 → F (π x) = ρ (f x) := by
  obtain ⟨s,hs,es⟩ := m.section_exists
  refine ⟨ρ.comp (f.comp s), fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := m.zero_class (s (π x)-x) (by simp [hs,hx]) (by simp [es])
  obtain ⟨w,hw⟩ := bound z
  have h := n.boundary w
  rw [hw,hz,map_sub,map_sub,sub_eq_zero] at h
  exact h

theorem Model.induced_exists (m : Model q π) (ha : ∀ z, a (q z) = -q (a z)) :
    ∃ A : H →ₗ[ℂ] H, Induces q π a A :=
  m.transport m a (fun z => ⟨-a z, by rw [map_neg,ha]⟩)

theorem diagram_exists {B : H →ₗ[ℂ] H} {σ : V × V →ₗ[ℂ] K}
    (m : Model q π) (n : Model (pairCone q b) σ) (hb : ∀ x, b (q x) = -q (b x))
    (ib : Induces q π b B) : ∃ i p, Diagram q b π σ B i p := by
  obtain ⟨i,hi⟩ := m.transport n (LinearMap.inr ℂ V V) (fun z => ⟨(0,z), by simp⟩)
  obtain ⟨p,hp⟩ := n.transport m (LinearMap.fst ℂ V V) (fun z => ⟨z.1,rfl⟩)
  exact ⟨i,p,m,n,hb,ib,hi,fun x y hx hy => hp (x,y) (Prod.ext hx hy)⟩

end Fracton
