import FiniteCoupling.Index

/-! Rotated strips. The projectors are the bottom occupation sectors.
At horizontal lengths four and five a test on charges 0 and 2 suffices.
In particular the middle bottom charge at length five is tested directly. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q D : Op V} {t e : ℝ}

def Bottoms (q : Op V) (e : ℝ) := Level (ham q) e ⊓ ker q

/-- For the physical action one takes T to be Q followed on the right
by linear particle–hole conjugation, and P to be the charge projectors. -/
structure Reflected (q D : Op V) where
  x : ℕ
  size : x = 4 ∨ x = 5
  P : ℕ → Op V
  T : Op V
  parts : ∀ {e z}, z ∈ Bottoms q e → z = ∑ i ∈ Finset.range x, P i z
  stable : ∀ {e z}, z ∈ Bottoms q e → ∀ i, P i z ∈ Bottoms q e
  grade : ∀ {e z}, z ∈ Bottoms q e → ∀ i, D (P i z) = (i:ℂ) • P i z
  maps : ∀ {e z}, z ∈ Bottoms q e → T z ∈ Bottoms q e
  inj : ∀ {e z}, e ≠ 0 → z ∈ Bottoms q e → T z = 0 → z = 0
  flip : ∀ {e z}, z ∈ Bottoms q e → ∀ i < x, T (P i z) = P (x-1-i) (T z)

structure RotatedTest (q D : Op V) (t : ℝ) where
  y : V
  ne : y ≠ 0
  trial : form (ham q) y ≤ t*‖y‖^2
  row : V →ₗ[ℂ] ℂ
  higher : ∀ x, D x = 0 → row x = 0 → x ≠ 0 → t*‖x‖^2 < form (ham q) x
  second : ∀ x, D x = (2:ℂ) • x → x ≠ 0 → t*‖x‖^2 < form (ham q) x

namespace RotatedTest
variable (a : RotatedTest q D t) (s : Symmetry q D) (r : Reflected q D)

include a in
theorem no_second (h : e ≤ t) {z : V} (hz : z ∈ Level (ham q) e)
    (hd : D z = (2:ℂ) • z) : z = 0 := by
  by_contra hn
  have hh := a.second _ hd hn
  rw [form_level hz] at hh
  exact not_le_of_gt hh (mul_le_mul_of_nonneg_right h (sq_nonneg _))

include a s in
theorem no_first (h : e ≤ t) (he : e ≠ 0) {z : V} (hz : z ∈ Bottoms q e)
    (hd : D z = z) : z = 0 := by
  have hq : star q z = 0 :=
    a.no_second h (preserve s.nil hz.1).2 (by rw [s.raises,hd,two_smul])
  have hl : ham q z = (e:ℂ) • z := mem_level.mp hz.1
  have hk : q z = 0 := hz.2
  rw [ham,add_apply,End.mul_apply,End.mul_apply,hk,hq,map_zero,map_zero,zero_add] at hl
  exact (smul_eq_zero.mp hl.symm).resolve_left (by exact_mod_cast he)

include a s r in
theorem trivial (h : e ≤ t) (he : e ≠ 0) {z : V} (hz : z ∈ Bottoms q e)
    (h₀ : a.row (r.P 0 z) = 0) (h₁ : a.row (r.P 0 (r.T z)) = 0) : z = 0 := by
  have small {u : V} (hu : u ∈ Bottoms q e) (hr : a.row (r.P 0 u) = 0)
      (i : ℕ) (hi : i ≤ 2) : r.P i u = 0 := by
    have hg := r.grade hu i
    have hs := r.stable hu i
    have hop : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hop with rfl|rfl|rfl
    · by_contra hn
      have hh := a.higher _ (by simpa using hg) hr hn
      rw [form_level hs.1] at hh
      exact not_le_of_gt hh (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    · exact a.no_first s h he hs (by simpa using hg)
    · exact a.no_second h hs.1 (by simpa using hg)
  calc
    z = ∑ i ∈ Finset.range r.x, r.P i z := r.parts hz
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hl : i ≤ 2
      · exact small hz h₀ i hl
      · apply r.inj he (r.stable hz i)
        rw [r.flip hz i (Finset.mem_range.mp hi)]
        exact small (r.maps hz) h₁ _ (by have := r.size; omega)

include a s r in
theorem count (d : LocalDerivative q) :
    ∃ e, 0 < e ∧ e ≤ t ∧ Ground q e 4 := by
  obtain ⟨e,z,ht,hz,hmem,hmin⟩ := bottom a.ne a.trial
  have hp := d.positive z hz
  rw [form_level hmem] at hp
  have he := pos_of_mul_pos_left hp (sq_nonneg _)
  let L := Level (ham q) e
  let S := Bottoms q e
  let l := a.row ∘ₗ r.P 0
  let f := l.prod (l ∘ₗ r.T)
  have hi : Function.Injective (f.domRestrict S) := by
    intro x y heq
    have hh : f (x.val-y.val) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact a.trivial s r ht he.ne' (S.sub_mem x.property y.property)
      (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  have hs : finrank ℂ S ≤ 2 := by
    have h := finrank_le_finrank_of_injective hi
    simpa [Module.finrank_prod] using h
  have hb : finrank ℂ L = 2*finrank ℂ S := doublets s.nil he.ne'
  let z' : L := ⟨z,hmem⟩
  letI : Nontrivial L := ⟨⟨z',0,fun h => hz (congrArg Subtype.val h)⟩⟩
  have hL : 0 < finrank ℂ L := finrank_pos
  have hS : 0 < finrank ℂ S := by omega
  letI : Nontrivial S := finrank_pos_iff.mp hS
  obtain ⟨w,hw⟩ := exists_ne (0 : S)
  have hw' : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  have lower {y : V} (hy : y ∈ S) (hn : r.P 0 y ≠ 0) : 4 ≤ finrank ℂ L :=
    s.four he.ne' hn (r.stable hy 0).1 (by simpa using r.grade hy 0) (r.stable hy 0).2
  have h₄ : 4 ≤ finrank ℂ L := by
    by_cases h : r.P 0 w.val = 0
    · apply lower (r.maps w.property)
      intro h'
      exact hw' (a.trivial s r ht he.ne' w.property (by rw [h,map_zero]) (by rw [h',map_zero]))
    · exact lower w.property h
  exact ⟨e,he,ht,show finrank ℂ L = 4 from by omega,hmin⟩

end RotatedTest
end FiniteCoupling
