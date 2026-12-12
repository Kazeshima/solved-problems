import FiniteCoupling.Sector

/-! A one-dimensional negative space in the selected charges is sufficient
to certify the multiplicity on the full active Fock space. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q P R C : Op V}

theorem bottom {t : ℝ} {y : V} (hn : y ≠ 0) (h : form (ham q) y ≤ t * ‖y‖^2) :
    ∃ (E : ℝ) (x : V), E ≤ t ∧ x ≠ 0 ∧ x ∈ Level (ham q) E ∧
      ∀ (F : ℝ) (z : V), z ≠ 0 → z ∈ Level (ham q) F → E ≤ F := by
  letI : Nontrivial V := ⟨⟨y,0,hn⟩⟩
  let R : {x : V // x ≠ 0} → ℝ := fun x => form (ham q) x.val / ‖x.val‖^2
  have hm : BddBelow (Set.range R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    unfold R
    rw [form_ham]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have eig : End.HasEigenvalue (ham q) ((⨅ x, R x : ℝ) : ℂ) :=
    (ham_symm q).hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨x,hx,hx'⟩ := eig.exists_hasEigenvector
  refine ⟨_,x,(ciInf_le hm ⟨y,hn⟩).trans ?_,hx',hx,?_⟩
  · exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mpr h
  · intro F z hz hz'
    exact (ciInf_le hm ⟨z,hz⟩).trans
      ((div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mpr (form_level hz').le)

/-- Variational data from the inertia tests. One witness has energy below
the cut. Inside the retained sectors a single linear equation suffices to
force a strictly larger energy. -/
structure IndexOne (q P R : Op V) (t : ℝ) where
  y : V
  ne : y ≠ 0
  trial : form (ham q) y ≤ t * ‖y‖^2
  row : V →ₗ[ℂ] ℂ
  higher : ∀ x, x ∈ kept P → x ∈ kept R → row x = 0 → x ≠ 0 →
    t * ‖x‖^2 < form (ham q) x

theorem IndexOne.count {t : ℝ} (a : IndexOne q P R t)
    (s : Halves q P R C) (d : LocalDerivative q) :
    ∃ E, 0 < E ∧ E ≤ t ∧ Ground q E 4 := by
  obtain ⟨E,x,he,hx,hl,hm⟩ := bottom a.ne a.trial
  have hp := d.positive x hx
  rw [form_level hl] at hp
  have he' := pos_of_mul_pos_left hp (sq_nonneg _)
  let L := Level (ham q) E
  let S := (L ⊓ kept P) ⊓ kept R
  have hinj : Function.Injective (a.row.domRestrict S) := by
    intro u v huv
    have hz : a.row (u.val - v.val) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    have h := S.sub_mem u.property v.property
    have hg := a.higher _ h.1.2 h.2 hz hn
    rw [form_level h.1.1] at hg
    exact not_le_of_gt hg (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hs : finrank ℂ S ≤ 1 := by simpa using finrank_le_finrank_of_injective hinj
  let x' : L := ⟨x,hl⟩
  letI : Nontrivial L := ⟨⟨x',0,fun h => hx (congrArg Subtype.val h)⟩⟩
  have hl' : 0 < finrank ℂ L := finrank_pos
  have hc : finrank ℂ L = 4*finrank ℂ S := s.count he'.ne'
  exact ⟨E,he',he,show finrank ℂ L = 4 from by omega,hm⟩

end FiniteCoupling
