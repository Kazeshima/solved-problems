import Ising.Regroup

/-! Products of defect ratios on separated sets. -/
noncomputable section
namespace Ising.Data
open Finset
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V]
  {G : Data V A} {U T : Finset A} {p q : Func V}

omit [Fintype V] in
theorem Marked.away (hp : G.Marked U p) (h : G.contact.Apart T U) :
    G.outside T p := by
  rintro x ⟨a,ha,hx⟩ ρ y z
  induction hp with
  | zero => rfl
  | add _ _ h1 h2 => rw [Pi.add_apply,Pi.add_apply,h1,h2]
  | atom L hl d hd =>
    have hm : monomial L (put ρ x y z) = monomial L ρ := by
      unfold monomial marks
      rw [side_true,side_false]
      congr 1
      refine List.map_congr_left fun v hv => ?_
      have hn : v ≠ x := by
        rintro rfl
        obtain ⟨b,hb,hb'⟩ := (hl v).mp hv
        exact h a ha b hb ⟨v,hx,hb'⟩
      simp only [Function.update_of_ne hn]
    exact congrArg (c d * ·) hm

theorem Marked.factor (hp : G.Marked U p) (hq : G.Marked T q)
    (h : G.contact.Apart U T) :
    summation (p*q) = summation p * summation q := by
  have he := hp.moment.2 (G.lift (fun _ => false)) ∅ (by simp [free]) q (hq.away h)
  simpa only [avg_empty] using he

variable [DecidableEq A] (G) (t : A → Bool) {F : Finset A}

omit [Fintype V] [DecidableEq V] in
theorem separated_parts (ht : T ⊆ G.contact.far F U) :
    G.edgePart t F (U ∪ T) = G.edgePart t F U * G.edgePart t (G.contact.far F U) T := by
  have h := (G.contact.apart_far F U).mono (Finset.Subset.refl U) ht
  have hdis : Disjoint (F \ (U ∪ G.contact.far F U))
      (G.contact.far F U \ (T ∪ G.contact.far (G.contact.far F U) T)) :=
    disjoint_left.mpr fun _ hl hr => (mem_sdiff.mp hl).2 (mem_union_right _ (mem_sdiff.mp hr).1)
  funext ρ
  unfold edgePart defect
  rw [Pi.mul_apply,G.contact.boundary_union ht, prod_union hdis,map_mul,
    G.contact.correction_mul _ _ h,Pi.mul_apply]
  ring

theorem cost_mul (ht : T ⊆ G.contact.far F U) :
    G.cost t F (U ∪ T) = G.cost t F U * G.cost t (G.contact.far F U) T := by
  rw [cost,G.separated_parts t ht]
  exact (G.marked_edgePart t F U).factor (G.marked_edgePart t _ T)
    ((G.contact.apart_far F U).mono (Finset.Subset.refl U) ht)

theorem ratio_mul (ht : T ⊆ G.contact.far F U) :
    G.defectRatio t F (U ∪ T) =
      G.defectRatio t F U * G.defectRatio t (G.contact.far F U) T := by
  unfold defectRatio ratio
  rw [G.cost_mul t ht, G.contact.far_union]
  let H := G.lift t
  let J := both (G.contact.far F U)
  conv => lhs; rw [← mul_one (G.cost t F U), ← H.Z_inv J]
  dsimp only [H,J]
  ring
end Ising.Data
