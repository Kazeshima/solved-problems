import SmallCoupling.Modes

/-! Embedding any one eigenvector of an even or odd polynomial in a second representation. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W]

open scoped InnerProductSpace

namespace Modes

variable {ι : Type} [DecidableEq ι] (R : Modes ι V) (S : Modes ι W)
  (B : Submodule ℂ W)

def Stable := ∀ i w, w ∈ B → S.m i w ∈ B ∧ star (S.m i) w ∈ B

theorem upto (t : Finset ι) {u : V} {y : W} (hu : u ≠ 0) (hy : y ∈ B)
    (h : ∀ i, R.m i u = 0) (k : ∀ i, S.m i y = 0) (b : S.Stable B) :
    ∃ A : V →ₗ[ℂ] W, A u = y ∧ (∀ v, A v ∈ B) ∧
      ∀ i ∈ t, Carries A (R.m i) (S.m i) ∧ Carries A (star (R.m i)) (star (S.m i)) := by
  induction t using Finset.induction_on with
  | empty =>
    let f := (innerₛₗ ℂ u).smulRight ((⟪u,u⟫_ℂ)⁻¹ • y)
    refine ⟨f,?_,fun v => B.smul_mem _ (B.smul_mem _ hy),by simp⟩
    change ⟪u,u⟫_ℂ • ((⟪u,u⟫_ℂ)⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ (mt inner_self_eq_zero.mp hu), one_smul]
  | @insert i t hi ih =>
    obtain ⟨A,ha,a,l⟩ := ih
    refine ⟨install (R.m i) (S.m i) A,?_,?_,?_⟩
    · exact (install_vacuum A (R.same i) (S.same i) (h i) (by rw [ha,k])).trans ha
    · intro v
      rw [installed]
      exact B.add_mem (b i _ (b i _ (a _)).2).1 (b i _ (a _)).2
    · intro j hj
      rcases Finset.mem_insert.mp hj with e | e
      · subst j
        exact ⟨install_left A (R.mm _ _) (S.mm _ _) (R.same _),
          install_right A (R.mm _ _) (S.mm _ _) (S.same _)⟩
      have d : i ≠ j := by rintro rfl; exact hi e
      exact ⟨install_keep A (l _ e).1 (R.mm _ _) ((ac_symm _ _).trans (R.diff d.symm))
          (S.mm _ _) ((ac_symm _ _).trans (S.diff d.symm)),
        install_keep A (l _ e).2 (R.diff d) (ac_star_zero (R.mm _ _))
          (S.diff d) (ac_star_zero (S.mm _ _))⟩

theorem into [Fintype ι] (b : S.Stable B) (hb : ∃ w ∈ B, w ≠ (0:W))
    {v : V} (hv : v ≠ 0) :
    ∃ A : V →ₗ[ℂ] W, A v ≠ 0 ∧ A v ∈ B ∧
      ∀ i, Carries A (R.m i) (S.m i) ∧ Carries A (star (R.m i)) (star (S.m i)) := by
  obtain ⟨w,hw,hn⟩ := hb
  obtain ⟨u,hu,h,r⟩ := R.reachable hv Finset.univ
  obtain ⟨y,hy,k,s⟩ := S.reachable hn Finset.univ
  have hm := s (· ∈ B) (fun i z p => (b _ _ p).1) hw
  obtain ⟨A,a,m,l⟩ := R.upto S B Finset.univ hu hm
    (fun i => h i (Finset.mem_univ _)) (fun i => k i (Finset.mem_univ _)) b
  let L := fun i => l i (Finset.mem_univ _)
  refine ⟨A,?_,m v,L⟩
  intro z
  apply hy
  rw [← a]
  exact r (fun x => A x = 0) (fun i x j => by
    change A (R.m i x) = 0
    rw [(L i).1, j, map_zero]) z

end Modes
end SmallCoupling
