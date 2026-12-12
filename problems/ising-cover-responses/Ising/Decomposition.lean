import Ising.Marked

/-! The two-sheet identity in the normalized high-field variable. -/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} (G : Data V A)
private theorem twice_half (x : ℝ) : 2 * c (x/2) = c x := by
  rw [two_mul, ← map_add]
  congr 1
  ring

private theorem compare_bonds (b : S) (x y u v : Bool) :
    (if x = v then 1 else b) * (if y = u then 1 else b) =
      (if x = u then 1 else b) * (if y = v then 1 else b) -
        (1-b^2) * (dis x y * dis u v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [dis,sign] <;> ring

private theorem neutral_algebra (b : S) (x y u v : Bool) (h : x ≠ y ∨ u ≠ v) :
    2 * ((if x = u then 1 else b) * (if y = v then 1 else b)) =
      (b+b) + (1-b)^2 * (dis x y * (dis x y * (dis u v * dis u v))) +
        (1-b^2) * (dis x y * dis u v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [dis,sign] at h ⊢ <;> ring

theorem bond_decomp (t : A → Bool) (a : A) :
    G.bond t a = G.active t a + G.neutral a := by
  unfold neutral
  by_cases h : t a = true
  · funext ρ
    simp only [active,h, Bool.false_eq_true,↓reduceIte, Pi.add_apply, Pi.sub_apply]
    have h1 : G.bond t a ρ = G.bond (fun _ => false) a ρ - 2*G.odd a ρ := by
      rw [odd,← mul_assoc,twice_half,map_sub,map_one,map_pow]
      simp only [bond,edge,lift,h, Bool.false_eq_true,↓reduceIte, Bool.not_true, Bool.not_false,
        monomial,marks_cons,marks_nil,side,mul_one]
      exact compare_bonds _ _ _ _ _
    rw [h1]; ring
  · have eq : G.bond t a = G.bond (fun _ => false) a := by
      funext ρ
      simp only [bond,edge,lift,h,Bool.false_eq_true,↓reduceIte]
    rw [eq]
    simp only [active,h,Bool.false_eq_true,↓reduceIte]
    ring

theorem neutral_boundary (a : A) (ρ : Pairing V)
    (h : ∃ v, G.incident a v ∧ ρ (v,true) ≠ ρ (v,false)) :
    G.neutral a ρ = c (G.b a) := by
  have hc : ρ (G.left a,true) ≠ ρ (G.left a,false) ∨
      ρ (G.right a,true) ≠ ρ (G.right a,false) := by
    obtain ⟨x,hx|hx,hn⟩ := h
    · exact Or.inl (hx.symm ▸ hn)
    · exact Or.inr (hx.symm ▸ hn)
  apply mul_left_cancel₀ two_ne
  simp only [neutral,Pi.sub_apply,active, Bool.false_eq_true, ↓reduceIte,
    Pi.add_apply, even, odd]
  rw [mul_sub,mul_add,← mul_assoc 2, twice_half, ← mul_assoc 2, twice_half]
  simp only [map_sub,map_pow,map_one,bond,edge,lift, Bool.false_eq_true, ↓reduceIte,
    monomial,marks_cons,marks_nil,side,mul_one]
  rw [neutral_algebra _ _ _ _ _ hc]
  ring

variable [DecidableEq A]

theorem boundary_prod (F D : Finset A) {f : Func V} (hf : G.Marked D f) :
    f * (∏ a ∈ F \ (D ∪ G.contact.far F D), G.neutral a) =
      fun ρ => c (∏ a ∈ F \ (D ∪ G.contact.far F D), G.b a) * f ρ := by
  funext ρ
  rw [Pi.mul_apply, Finset.prod_apply, map_prod, mul_comm (f ρ)]
  by_cases hz : f ρ = 0
  · rw [hz,mul_zero,mul_zero]
  congr 1
  refine Finset.prod_congr rfl fun a ha => G.neutral_boundary _ _ ?_
  have hfar : a ∉ G.contact.far F D := fun h =>
    (mem_sdiff.mp ha).2 (mem_union_right _ h)
  rw [Contact.mem_far,not_and] at hfar
  specialize hfar (mem_sdiff.mp ha).1
  push_neg at hfar
  obtain ⟨e,he,x,hx,hai⟩ := hfar
  exact ⟨x,hai,fun h => hz (hf.vanish ⟨e,he,hx⟩ ρ h)⟩

def edgePart (t : A → Bool) (F D : Finset A) : Func V :=
  fun ρ => c (∏ a ∈ F \ (D ∪ G.contact.far F D), G.b a) * G.defect t D ρ

theorem marked_edgePart (t : A → Bool) (F D : Finset A) :
    G.Marked D (G.edgePart t F D) :=
  (G.marked_defect t D).scale (Finset.prod_nonneg fun a _ => G.pos a)

/-- The normalized pair weight of the trivial cover, expanded over the
bonds distinguishing the two signings. -/
theorem decompose (t : A → Bool) (F : Finset A) :
    (∏ a ∈ F, G.bond (fun _ => false) a) =
      ∑ D ∈ F.powerset, G.edgePart t F D * ∏ a ∈ G.contact.far F D, G.bond t a := by
  have h := G.contact.expand (G.active (fun _ => false)) (G.active t) F G.neutral
  simp_rw [← G.bond_decomp] at h
  rw [h]
  refine Finset.sum_congr rfl fun D _ => ?_
  exact congrArg (fun f => f * ∏ a ∈ G.contact.far F D, G.bond t a)
    (G.boundary_prod F D (G.marked_defect t D))

@[simp] theorem edgePart_empty (t : A → Bool) (F : Finset A) : G.edgePart t F ∅ = 1 := by
  funext ρ; simp [edgePart,defect]

variable [Fintype V] [DecidableEq V]

theorem Watanabe (t : A → Bool) (F : Finset A) :
    G.Z F ^ 2 = (G.lift t).Z (both F) +
      ∑ D ∈ F.powerset.erase ∅, ∑ ρ,
        (G.lift t).weight (both (G.contact.far F D)) ρ * G.edgePart t F D ρ := by
  rw [← G.trivial_Z, G.lift_Z, G.decompose t, sum_all_F,
    ← add_sum_erase _ _ (show ∅ ∈ F.powerset by simp)]
  simp only [edgePart_empty, one_mul, Contact.far_empty, ← lift_Z]
  congr 1
  exact Finset.sum_congr rfl fun D _ => G.summation_mul t _ _
end Ising.Data
