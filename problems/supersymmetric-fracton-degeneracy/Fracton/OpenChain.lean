import Fracton.Resolution
import Fracton.Chain

/-! Exact ground-state count of the recursively defined periodic complex at every length. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

namespace Path

theorem Valid.pair_anti {P : Path} (h : P.Valid) (z : P.V × P.V) :
    P.a.prodMap P.a (pairCone P.q P.b z) = -pairCone P.q P.b (P.a.prodMap P.a z) := by
  obtain ⟨x,y⟩ := z
  simp [h.ab,h.aq,neg_add,add_comm]

end Path
namespace Resolution

theorem step {P : Path} (M : Resolution P) (h : P.Valid)
    (e : Path.Iso P P.flip) (f : Path.Iso P.right P.right.flip) :
    ∃ N : Resolution P.right, N.stats = M.stats.step := by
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
  exact ⟨N,he.transition⟩

def amplify (k : ℤ) (z : Profile) : Profile := ⟨k*z.F,k*z.R,k*z.J,k*z.T⟩

theorem amplify_step (k : ℤ) (z : Profile) : (amplify k z).step = amplify k z.step := by
  simp only [amplify,Profile.step]
  congr 1 <;> ring

theorem amplify_close (k : ℤ) (z : Profile) : (amplify k z).close = k*z.close := by
  simp only [amplify,Profile.close]
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {q : V →ₗ[ℂ] V}

theorem exists_line (hq : ∀ x, q (q x) = 0) (n : ℕ) :
    ∃ M : Resolution (Path.line q n), M.stats = amplify (count q) (chain n) := by
  induction n with
  | zero =>
    obtain ⟨π,m⟩ := homology_exists q hq
    refine ⟨initial m,?_⟩
    rw [initial_stats]
    simp [amplify,chain,mul_comm]
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := M.step (Path.valid hq n)
      (Path.reflection q n) (Path.reflection q (n+1))
    exact ⟨N,hN.trans ((congrArg Profile.step hM).trans (amplify_step _ _))⟩

end Resolution

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {q : V →ₗ[ℂ] V}

theorem open_count (hq : ∀ x, q (q x) = 0) (n : ℕ) :
    count (Path.line q n).q = count q * (chain n).F := by
  obtain ⟨M,hM⟩ := Resolution.exists_line hq n
  exact M.model.dimension.symm.trans (congrArg Profile.F hM)

/-- An arbitrary background differential may be present before the chain is added. -/
theorem closed_count (hq : ∀ x, q (q x) = 0) (n : ℕ) :
    (count (Path.line q n).close : ℝ) = count q * periodic (n+1) := by
  obtain ⟨M,hM⟩ := Resolution.exists_line hq n
  rw [M.close_count (Path.valid hq n),hM,Resolution.amplify_close,Int.cast_mul,periodic_count]

theorem single_chain (n : ℕ) :
    (count (Path.line (0 : ℂ →ₗ[ℂ] ℂ) n).close : ℝ) = periodic (n+1) := by
  rw [closed_count (by simp)]
  simp [count,rk,size]

end Fracton
