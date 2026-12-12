import SmallCoupling.PairWeights
import SmallCoupling.Transport
import Fracton.OpenChain

/-! A realization of the signed step on homology. The ungraded extension uses Fracton.OpenChain. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

set_option maxHeartbeats 600000 in
theorem realize_step {P : Path} (M : Resolution P) (h : P.Valid)
    {G : End ℂ P.V} {z : ℂ} (c : Colored P G z) (hz : z ≠ 0)
    {e : Path.Iso P P.flip} (s : Mirror.Respects e G G)
    {f : Path.Iso P.right P.right.flip} (t : Mirror.Respects f (along z G) (along z G))
    {F : End ℂ M.H} (u : Induces P.q M.π G F) :
    ∃ (N : Resolution P.right) (Z : End ℂ N.H),
      Induces P.right.q N.π (along z G) Z ∧
        data Z N.A N.B = Data.next z (data F M.A M.B) := by
  obtain ⟨σ,m⟩ := homology_exists (pairCone P.q P.b) (pairCone_square h.nil h.bq)
  obtain ⟨C,hC⟩ := m.induced_exists h.pair_anti
  obtain ⟨i,p,d⟩ := diagram_exists M.model m h.bq M.right
  let N : Resolution P.right := {
    H := M.H × M.H × Homology (pairCone P.q P.b)
    π := sectors M.π σ
    A := sectorA M.A C
    B := sectorB i p
    model := d.sectors_model
    left := Diagram.left_induced M.left hC
    right := d.right_induced }
  have hc : ∀ z, pairCone P.q P.b z = 0 →
      pairCone P.q P.b (P.a.prodMap P.a z) = 0 := by
    intro z hz
    simpa only [hz,map_zero,neg_eq_zero] using (h.pair_anti z).symm
  obtain ⟨hl,hr⟩ := d.natural M.left h.a_cycles hC hc
  have he : Extension M.A M.B C i p N.A N.B := {
    old_reflection := M.symmetry h e
    new_reflection := N.symmetry h.step f
    anticommutation := M.model.anti M.left M.right h.a_cycles h.b_cycles h.ab
    exact_left := d.exact_left
    exact_middle := d.exact_middle
    exact_right := d.exact_right
    natural_left := hl
    natural_right := hr
    left_image := sectorA_range M.A C
    left_kernel := sectorA_ker M.A C
    right_image := by rw [← d.exact_right]; exact sectorB_range _ _
    right_kernel := by rw [← d.exact_left,← d.exact_middle]; exact sectorB_ker _ _ }
  have wp := weight_pair c.q c.b
  obtain ⟨J,w⟩ := induce m wp
  obtain ⟨gi,gp⟩ := weight_maps d c.q c.b hz u w
  have v : Induces P.right.q N.π (along z G) (triple z F J) :=
    weighted_sectors u w
  exact ⟨N,triple z F J,v, weighted_step he
    (induced_homog M.model c.q hz u M.left h.a_cycles c.a)
    (induced_homog M.model c.q hz u M.right h.b_cycles c.b)
    (induced_homog m wp hz w hC hc (weight_diag z c.a)) gi gp
    (induced_homog N.model c.right.q hz v N.left h.step.a_cycles c.right.a)
    (induced_homog N.model c.right.q hz v N.right h.step.b_cycles c.right.b)
    hz (reflected M h c hz u s) (reflected N h.step c.right hz v t)⟩

end SmallCoupling.Graded
