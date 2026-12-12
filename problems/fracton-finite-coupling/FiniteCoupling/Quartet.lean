import FiniteCoupling.Window

/-! A charge-zero trial state forces a quartet in a low-energy window.
The charge-conjugate pair of bottom states has charges 0 and k−1. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Only the action of particle–hole conjugation on the indicated equations is used. -/
structure Symmetry (q D : Op V) where
  C : V → V
  k : ℝ
  hk : 1 < k
  nil : q * q = 0
  lowers : ∀ x, D (q x) = q (D x) - q x
  raises : ∀ x, D (star q x) = star q (D x) + star q x
  nonzero : ∀ x, x ≠ 0 → C x ≠ 0
  reflect : ∀ x, D x = 0 → D (C x) = (k:ℂ) • C x
  swap : ∀ x, q x = 0 → star q (C x) = 0
  preserve : ∀ {E : ℝ} {x : V}, x ∈ Level (ham q) E → C x ∈ Level (ham q) E

def Ground (q : Op V) (E : ℝ) (d : ℕ) : Prop :=
  finrank ℂ (Level (ham q) E) = d ∧
  ∀ (F : ℝ) (x : V), x ≠ 0 → x ∈ Level (ham q) F → E ≤ F

namespace Symmetry
variable {q D : Op V} (s : Symmetry q D)
include s

theorem invariant : ∀ x ∈ ker D, ham q x ∈ ker D := by
  intro x hx
  rw [mem_ker] at hx ⊢
  simp [ham,s.lowers,s.raises,hx]

theorem four {E : ℝ} (he : E ≠ 0) {x : V} (hn : x ≠ 0)
    (hx : x ∈ Level (ham q) E) (hd : D x = 0) (hk : q x = 0) :
    4 ≤ finrank ℂ (Level (ham q) E) := by
  let S := Level (ham q) E ⊓ ker q
  let y := q (s.C x)
  have hc := s.preserve hx
  have hn' : y ≠ 0 := by
    intro hy
    have e := mem_level.mp hc
    change q (s.C x) = 0 at hy
    simp only [ham,add_apply,End.mul_apply,s.swap x hk,hy,map_zero,add_zero] at e
    exact (smul_ne_zero (show (E:ℂ) ≠ 0 by exact_mod_cast he) (s.nonzero x hn)) e.symm
  have hy : D y = (s.k:ℂ) • y - y := by
    unfold y
    rw [s.lowers,s.reflect _ hd,map_smul]
  let a : S := ⟨x,hx,hk⟩
  let b : S := ⟨y,(FiniteCoupling.preserve s.nil hc).1,nil_apply s.nil _⟩
  have hlin : LinearIndependent ℂ ![a,b] := by
    rw [linearIndependent_fin2]
    refine ⟨fun h => hn' (congrArg Subtype.val h),?_⟩
    intro c h
    have eq : c • y = x := congrArg Subtype.val h
    have heq := congrArg D eq
    rw [map_smul,hy,smul_sub,smul_comm c,eq,hd] at heq
    have ht : ((s.k:ℂ) - 1) • x = 0 := by rw [sub_smul,one_smul,heq]
    exact (smul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast s.hk.ne')) hn) ht
  have hdim : 2 ≤ finrank ℂ S := by simpa using hlin.fintype_card_le_finrank
  rw [doublets s.nil he]
  exact Nat.mul_le_mul_left 2 hdim

theorem quartet {p : V →ₗ[ℂ] W} {t : ℝ} (h : Window (ham q) t p)
    (hpos : ∀ x, x ≠ 0 → 0 < form (ham q) x)
    (hneg : ∀ x, D x = -x → p x = 0)
    {z : V} (hn : z ≠ 0) (hd : D z = 0) (hz : form (ham q) z ≤ t * ‖z‖^2) :
    ∃ E, 0 < E ∧ E ≤ t ∧ Ground q E 4 := by
  obtain ⟨E,x,he,hx,hdx,hlev⟩ := low_vector q (ker D) s.invariant hd hn hz
  have hE : 0 < E := by
    have hp := hpos x hx
    rw [form_level hlev] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  have hk : q x = 0 := by
    by_contra hq
    have hdn : D (q x) = -(q x) := by rw [s.lowers,mem_ker.mp hdx,map_zero,zero_sub]
    have hi := h.above _ hq (hneg _ hdn)
    rw [form_level (FiniteCoupling.preserve s.nil hlev).1] at hi
    exact not_le_of_gt hi (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hl := s.four hE.ne' hx hlev hdx hk
  refine ⟨E,hE,he,le_antisymm (h.level_bound he) hl,?_⟩
  intro F y hy hm
  by_cases hf : F ≤ t
  · exact (h.unique (ham_symm q) he hl hy hm hf).symm.le
  · exact he.trans (le_of_not_ge hf)

end Symmetry
end FiniteCoupling
