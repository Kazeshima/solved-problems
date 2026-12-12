import SmallCoupling.Intertwine
import SmallCoupling.Hamiltonian

/-! Spectral transfer for the periodic chain. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W]

open ContinuousLinearMap

namespace Carries

omit [CompleteSpace V] [CompleteSpace W]
variable {A : V →ₗ[ℂ] W} {a c : Op V} {b d : Op W}

theorem mul (ha : Carries A a b) (hc : Carries A c d) : Carries A (a*c) (b*d) := by
  intro v
  rw [mul_apply, mul_apply, ha, hc]

theorem add (ha : Carries A a b) (hc : Carries A c d) : Carries A (a+c) (b+d) := by
  intro v
  rw [add_apply, add_apply, map_add, ha, hc]

theorem smul (h : Carries A a b) (r : ℝ) : Carries A (r • a) (r • b) := by
  intro v
  rw [smul_apply, smul_apply, A.map_smul_of_tower, h]

theorem sum {ι : Type} [Fintype ι] {f : ι → Op V} {g : ι → Op W}
    (h : ∀ i, Carries A (f i) (g i)) : Carries A (∑ i, f i) (∑ i, g i) := by
  intro v
  rw [sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

end Carries

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V) (M : Chain n W)

def modes : Modes (ZMod n ⊕ ZMod n) V where
  m := Sum.elim L.x L.h
  mm := by
    rintro (i|i) (j|j)
    · exact L.xx _ _
    · exact L.xh _ _
    · exact L.hx _ _
    · exact L.hh _ _
  md := by
    rintro (i|i) (j|j) <;> simp [L.xd,L.xhd,L.hxd,L.hd]

theorem carries_H {A : V →ₗ[ℂ] W}
    (h : ∀ i, Carries A (L.modes.m i) (M.modes.m i) ∧
      Carries A (star (L.modes.m i)) (star (M.modes.m i))) (g : ℝ) :
    Carries A (H (L.Q g)) (H (M.Q g)) := by
  have x : ∀ i, Carries A (L.x i) (M.x i) := fun i => (h (.inl i)).1
  have y : ∀ i, Carries A (L.h i) (M.h i) := fun i => (h (.inr i)).1
  have a : ∀ i, Carries A (star (L.x i)) (star (M.x i)) := fun i => (h (.inl i)).2
  have b : ∀ i, Carries A (star (L.h i)) (star (M.h i)) := fun i => (h (.inr i)).2
  have e : Carries A (L.Q g) (M.Q g) := by
    unfold Q Q₀ U q
    exact (Carries.sum fun i => ((x i).mul (x (i+1))).mul (y i)).add ((Carries.sum x).smul g)
  have f : Carries A (star (L.Q g)) (star (M.Q g)) := by
    simp only [Q,Q₀,U,q,star_add,star_sum,star_mul,star_smul,star_trivial]
    exact (Carries.sum fun i => (b i).mul ((a (i+1)).mul (a i))).add ((Carries.sum a).smul g)
  exact (e.mul f).add (f.mul e)

theorem into_space {g e : ℝ} (h : Ground (L.Q g) e)
    (B : Submodule ℂ W) (b : M.modes.Stable B) (hb : ∃ w ∈ B, w ≠ (0:W)) :
    ∃ w ∈ B, w ≠ (0:W) ∧ H (M.Q g) w = (e:ℂ) • w := by
  obtain ⟨v,hv,a⟩ := h.eigen
  obtain ⟨A,z,m,d⟩ := L.modes.into M.modes B b hb hv
  refine ⟨A v,m,z,?_⟩
  rw [← L.carries_H M d g, a, map_smul]

theorem transfer [Nontrivial W] {g e : ℝ} (h : Ground (L.Q g) e) :
    ∃ w, w ≠ (0:W) ∧ H (M.Q g) w = (e:ℂ) • w := by
  obtain ⟨v,hv⟩ := exists_ne (0:W)
  obtain ⟨w,_,hw,d⟩ := L.into_space M h ⊤ (by simp [Modes.Stable]) ⟨v,by simp,hv⟩
  exact ⟨w,hw,d⟩

theorem any_ground_le [Nontrivial W] {g e f : ℝ}
    (h : Ground (L.Q g) e) (j : Ground (M.Q g) f) : f ≤ e := by
  obtain ⟨w,hw,d⟩ := L.transfer M h
  have t := (j.lower w).trans_eq (energy_of_eigen d)
  exact le_of_mul_le_mul_right t (pow_pos (norm_pos_iff.mpr hw) 2)

theorem same_ground [Nontrivial V] [Nontrivial W] {g e f : ℝ}
    (h : Ground (L.Q g) e) (j : Ground (M.Q g) f) : e = f :=
  le_antisymm (M.any_ground_le L j h) (L.any_ground_le M h j)

end Chain
end SmallCoupling
