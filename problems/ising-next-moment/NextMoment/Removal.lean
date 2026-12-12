import NextMoment.Weights

/-! A removal injection in the weighted family of obstructions. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable (P : Parameters E)

def vertex (G : Cover V E I) (P : Parameters E) (A : Finset E) (v : V) :=
  ∏ i ∈ G.star A v, P.b i

def wt (G : Cover V E I) (P : Parameters E) (A : Finset E) (U : Finset V) (D : Finset E) :=
  (∏ v ∈ U, G.vertex P A v) * ∏ i ∈ D, P.tau i

theorem vertex_pos (G : Cover V E I) (A : Finset E) (v : V) :
    0 < G.vertex P A v := P.mass_pos _

theorem vertex_le (G : Cover V E I) (A : Finset E) (v : V) :
    G.vertex P A v ≤ 1 := P.mass_le _

theorem wt_pos (G : Cover V E I) (A : Finset E) (U : Finset V) (D : Finset E) :
    0 < G.wt P A U D :=
  mul_pos (prod_pos (fun v _ => G.vertex_pos P A v)) (prod_pos (fun i _ => P.tau_pos i))

variable (A : Finset E)

open scoped Classical in
def family (G : Cover V E I) (A : Finset E) (U : Finset V) :=
  A.powerset.filter (G.Failed U)

theorem mem_family :
    D ∈ G.family A U ↔ D ⊆ A ∧ G.Failed U D := by
  classical
  simp [family]

theorem wt_erase (G : Cover V E I) (U : Finset V) (he : e ∈ D) :
    G.wt P A U D = P.tau e * G.wt P A U (D.erase e) := by
  unfold wt
  rw [← mul_prod_erase D P.tau he]
  ring

theorem removal_mass (G : Cover V E I) (U : Finset V) (e : E) :
    (∑ D ∈ (G.family A U).filter (fun D => e ∈ G.removable U D), G.wt P A U D) ≤
      P.prob e * ∑ D ∈ G.family A U, G.wt P A U D := by
  classical
  let R := (G.family A U).filter (fun D => e ∈ G.removable U D)
  let Y := (G.family A U).filter (fun D => e ∉ G.removable U D)
  let f := fun D : Finset E => D.erase e
  have he (D) (hd : D ∈ R) := (mem_removable.mp (mem_filter.mp hd).2).1
  have sub : R.image f ⊆ Y := by
    intro L hl
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hl
    obtain ⟨old,now⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_family A |>.mpr ⟨(erase_subset ..).trans
      ((mem_family A).mp old).1,(mem_removable.mp now).2⟩,?_⟩
    exact fun h => not_mem_erase e D (mem_removable.mp h).1
  have inj : Set.InjOn f ↑R := by
    intro D hd B hb eq
    exact (insert_erase (he D hd)).symm.trans ((congrArg (insert e) eq).trans (insert_erase (he B hb)))
  let w := G.wt P A U
  have hr : (∑ D ∈ R, w D) ≤ P.tau e * ∑ D ∈ Y, w D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (f := w) (fun _ _ _ => (G.wt_pos P A U _).le))
      (P.tau_pos e).le)
    rw [sum_image inj,mul_sum]
    exact (sum_congr rfl fun D hd => G.wt_erase P A U (he D hd)).le
  have hh := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (P.prob_lt e).le)
  rw [mul_right_comm (P.tau e),P.odds] at hh
  have split : (∑ D ∈ R, w D) + (∑ D ∈ Y, w D) = ∑ D ∈ G.family A U, w D :=
    sum_filter_add_sum_filter_not _ (fun D => e ∈ G.removable U D) _
  change (∑ D ∈ R, w D) ≤ P.prob e * ∑ D ∈ G.family A U, w D
  rw [← split]
  linarith

end Cover
end
end NextMoment
