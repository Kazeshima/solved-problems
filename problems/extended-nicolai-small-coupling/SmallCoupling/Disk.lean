import SmallCoupling.Mass
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The unit-disk spectral condition descends to subquotients and bounds traces. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def InDisk (G : End ℂ V) :=
  ∀ c : ℂ, 1 < ‖c‖ → ∀ v, G v = c • v → v = 0

variable {G : End ℂ V} {F : End ℂ W}

theorem InDisk.prod (a : InDisk G) (b : InDisk F) : InDisk (G.prodMap F) := by
  rintro c hc ⟨x,y⟩ h
  exact Prod.ext (a c hc _ (Prod.mk.inj h).1) (b c hc _ (Prod.mk.inj h).2)

theorem InDisk.smul (a : InDisk G) {z : ℂ} (h : ‖z‖ = 1) : InDisk (z • G) := by
  intro c hc v hv
  have p : z ≠ 0 := by intro e; simp [e] at h
  apply a (z⁻¹*c) (by rwa [norm_mul,norm_inv,h,inv_one,one_mul]) v
  rw [← smul_smul,← hv,smul_apply,inv_smul_smul₀ p]

theorem InDisk.neg (a : InDisk G) : InDisk (-G) := by
  simpa only [neg_one_smul] using a.smul (z := -1) (by simp)

theorem InDisk.id (V : Type) [AddCommGroup V] [Module ℂ V] :
    InDisk (LinearMap.id : End ℂ V) := by
  intro c hc v h
  have t : (1-c) • v = 0 := by rw [sub_smul,one_smul,← h,id_apply,sub_self]
  exact (smul_eq_zero.mp t).resolve_left (by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hc
    exact (lt_irrefl _ hc))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem InDisk.factor (a : InDisk G) (f : V →ₗ[ℂ] W) (surj : Function.Surjective f)
    (h : ∀ x, F (f x) = f (G x)) : InDisk F := by
  intro c hc w hw
  let d : End ℂ V := G - c • LinearMap.id
  let e : End ℂ W := F - c • LinearMap.id
  have inj : Function.Injective d :=
    ker_eq_bot.mp (ker_eq_bot'.mpr (fun v hv => a _ hc v (sub_eq_zero.mp hv)))
  have onto : Function.Surjective e := by
    intro x
    obtain ⟨v,rfl⟩ := surj x
    obtain ⟨u,rfl⟩ := LinearMap.injective_iff_surjective.mp inj v
    exact ⟨f u,by simp [e,d,h]⟩
  apply (LinearMap.injective_iff_surjective.mpr onto)
  simp [e,hw]

theorem InDisk.subquotient (a : InDisk G) {S : Submodule ℂ V} (s : Keeps G S)
    (f : V →ₗ[ℂ] W) (onto : S.map f = ⊤)
    (h : ∀ x ∈ S, F (f x) = f (G x)) : InDisk F := by
  have d : InDisk (G.restrict s) :=
    fun c hc x hx => Subtype.ext (a c hc _ (congrArg Subtype.val hx))
  apply d.factor (f.comp S.subtype) _ (fun x => h _ x.property)
  rw [← LinearMap.range_eq_top,range_comp,range_subtype,onto]

omit [FiniteDimensional ℂ W] in
theorem InDisk.bound (a : InDisk G) : ‖trace ℂ V G‖ ≤ (finrank ℂ V : ℝ) := by
  suffices ∀ n : ℕ, finrank ℂ V = n → ‖trace ℂ V G‖ ≤ (n:ℝ) from this _ rfl
  intro n hn
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases n with _|n
    · have u : (⊤ : Submodule ℂ V) = ⊥ :=
        Submodule.finrank_eq_zero.mp ((finrank_top _ _).trans hn)
      rw [← chi_top,u,chi_bot,norm_zero,Nat.cast_zero]
    haveI : Nontrivial V := finrank_pos_iff.mp (by rw [hn]; omega)
    obtain ⟨c,hs⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ G
    have hc := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    have e := hv.apply_eq_smul
    have p : ‖c‖ ≤ 1 := le_of_not_gt fun t => hv.2 (a c t v e)
    let f := (LinearMap.id : End ℂ ℂ).smulRight v
    have iz : LinearMap.ker f = ⊥ := by
      apply ker_eq_bot'.mpr
      exact fun _ h => (smul_eq_zero.mp h).resolve_right hv.2
    have hf : Homog (c • LinearMap.id) G f 1 := by
      intro r
      change G (r • v) = (1:ℂ) • ((c*r) • v)
      rw [map_smul,e,one_smul,smul_smul,mul_comm]
    let S := LinearMap.range f
    have fs : finrank ℂ S = 1 :=
      (finrank_range_of_inj (ker_eq_bot.mp iz)).trans (finrank_self ℂ)
    have cs : chi G S = c := by
      rw [show S = LinearMap.range f from rfl, hf.chi_range one_ne_zero, iz,
        chi_bot,map_smul,smul_eq_mul,trace_id,finrank_self]
      simp
    let B := S.mapQ S G (fun x hx => hf.range x hx)
    have db : InDisk B := a.factor S.mkQ S.mkQ_surjective (fun _ => rfl)
    have dim : finrank ℂ (V ⧸ S) = n := by
      have := S.finrank_quotient_add_finrank
      omega
    have b := ih n (Nat.lt_succ_self _) db dim
    have t : Homog G B S.mkQ 1 := fun _ => (one_smul ℂ _).symm
    have u := t.chi_range one_ne_zero
    rw [range_mkQ,chi_top,ker_mkQ,cs,one_mul] at u
    rw [← sub_add_cancel (trace ℂ V G) c,← u,Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add b p)

end SmallCoupling.Graded
