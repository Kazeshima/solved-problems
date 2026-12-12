import SmallCoupling.Disk
import Fracton.Choose

/-! Trace of a homogeneous differential on cycles modulo boundaries. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def homTrace (q G : End ℂ V) :=
  chi G (LinearMap.ker q) - chi G (LinearMap.range q)

variable {q a G : End ℂ V} {π : V →ₗ[ℂ] W} {A F : End ℂ W} {z : ℂ}

theorem induce (m : Model q π) (h : Homog G G q z) :
    ∃ F, Induces q π G F :=
  m.transport m G (fun x => ⟨z • G x,by rw [map_smul,h]⟩)

theorem induced_homog (m : Model q π) (h : Homog G G q z) (hz : z ≠ 0)
    (u : Induces q π G F) (i : Induces q π a A)
    (p : ∀ x, q x = 0 → q (a x) = 0) {w : ℂ} (e : Homog G G a w) :
    Homog F F A w := by
  intro x
  obtain ⟨v,hv,rfl⟩ := m.representative x
  have t : q (G v) = 0 := h.ker hz _ hv
  rw [i _ hv,u _ (p _ hv),u _ hv,i _ t,e,map_smul]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem hom_trace_eq (m : Model q π) (h : Homog G G q z) (hz : z ≠ 0)
    (u : Induces q π G F) : trace ℂ W F = homTrace q G := by
  have e := chi_map (f := π) (F := F) (z := 1) (h.ker hz)
    (fun x hx => by rw [u _ hx,one_smul]) one_ne_zero
  rwa [m.cycle_image,chi_top,m.ker_ident,one_mul] at e

theorem induced_disk (m : Model q π) (h : Homog G G q z) (hz : z ≠ 0)
    (u : Induces q π G F) (d : InDisk G) : InDisk F :=
  d.subquotient (h.ker hz) π m.cycle_image u

theorem chi_on_cycles (m : Model q π) (h : Homog G G q z) (hz : z ≠ 0)
    (u : Induces q π G F) (i : Induces q π a A)
    (p : ∀ x, q x = 0 → q (a x) = 0) {w : ℂ} (e : Homog G G a w) :
    chi F (LinearMap.range A) =
      chi G ((LinearMap.ker q).map a ⊔ LinearMap.range q) - chi G (LinearMap.range q) := by
  let S := (LinearMap.ker q).map a ⊔ LinearMap.range q
  have t : Keeps G S := (e.image (h.ker hz)).sup h.range
  have r : S.map π = LinearMap.range A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨_,⟨b,hb,rfl⟩,_,⟨c,rfl⟩,rfl⟩ := mem_sup.mp hy
      exact ⟨π b, by rw [map_add, m.boundary, add_zero, i b hb]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨b,hb,rfl⟩ := m.representative x
      exact ⟨a b, mem_sup_left ⟨b,hb,rfl⟩,(i b hb).symm⟩
  have v : S ≤ LinearMap.ker q := by
    apply sup_le
    · rintro _ ⟨b,hb,rfl⟩
      exact p b hb
    · rintro _ ⟨b,rfl⟩
      exact m.nil b
  have k : S ⊓ LinearMap.ker π = LinearMap.range q := by
    apply le_antisymm
    · exact (inf_le_inf_right _ v).trans_eq m.ker_ident
    · refine le_inf le_sup_right ?_
      rintro _ ⟨b,rfl⟩
      exact m.boundary b
  rw [← r,chi_map t (z := 1) (fun x hx => by rw [u _ (v hx),one_smul])
    one_ne_zero,k,one_mul]

omit [FiniteDimensional ℂ W] in
theorem anti_bound (h : Homog G G q (-1)) (d : InDisk G) (nil : ∀ x, q (q x) = 0) :
    ‖trace ℂ V G‖ ≤ (count q : ℝ) := by
  obtain ⟨p,m⟩ := homology_exists q nil
  obtain ⟨f,u⟩ := induce m h
  have b := (induced_disk m h (by norm_num) u d).bound
  have r : homTrace q G = trace ℂ V G := by
    rw [homTrace,h.chi_range (by norm_num)]
    ring
  rw [hom_trace_eq m h (by norm_num) u,r] at b
  rw [← m.dimension,size,Int.cast_natCast]
  exact b

end SmallCoupling.Graded
