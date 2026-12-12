import SparseWH.Qutrit

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Qutrit

theorem off (i x y : X) (h : x ≠ y) :
    M i true x y = -M i false x y := by
  simp only [M,if_neg h,b,Ports.sign]
  split <;> ring

def sumAt (i x y u v : X) :=
  ∑ t, M i t x y * conj (M i t u v)

theorem diag (i x : X) (t) : M i t x x = if i=x then 1 else a := by
  simp [M]

theorem two_diag (x u : X) :
    2 * ∑ i, sumAt i x x u u = 3 * pair x x u u := by
  simp only [sumAt,Fintype.sum_bool,diag]
  by_cases h : x=u
  · subst u
    obtain ⟨j,hj⟩ : ∃ j : X, x ≠ j := by
      have hh : ∀ i : X, ∃ j : X, i ≠ j := by decide
      exact hh x
    obtain ⟨k,hk,hjk⟩ := third x j hj
    rw [sum3 _ hj hk hjk]
    norm_num [pair,Ne.symm hj,Ne.symm hk,norm_a]
  obtain ⟨k,hk,gk⟩ := third x u h
  rw [sum3 _ h hk gk]
  simp [pair,h,Ne.symm h,Ne.symm hk,Ne.symm gk,norm_a]
  linear_combination 2 * real_a

theorem same_off : ∀ x y u v i : X, x ≠ y → u ≠ v → i ≠ x → i ≠ y →
    i ≠ u → i ≠ v → Same x y u v := by
  unfold Same
  decide +kernel

theorem two_off (x y u v : X) (h : x ≠ y) (g : u ≠ v) :
    2 * ∑ i, sumAt i x y u v = 3 * pair x y u v := by
  obtain ⟨j,hj,gj⟩ := third x y h
  rw [sum_eq_single j]
  · by_cases he : Same x y u v
    · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · norm_num [sumAt,Fintype.sum_bool,M,h,Ne.symm hj,Ne.symm gj,pair_self,norm_b]
      norm_num [sumAt,Fintype.sum_bool,M,h,Ne.symm h,Ne.symm hj,Ne.symm gj,
        pair,norm_b]
    have hk : j=u ∨ j=v := by
      by_cases hu : j=u
      · exact Or.inl hu
      by_cases hv : j=v
      · exact Or.inr hv
      exact (he (same_off x y u v j h g (Ne.symm hj) (Ne.symm gj) hu hv)).elim
    simp [pair_zero he,sumAt,M,g,hk]
  · intro i _ hi
    have hu := (full x y j h hj gj i).elim Or.inl (fun h => Or.inr (h.resolve_right hi))
    simp [sumAt,M,h,hu]
  simp

theorem coeff (x y u v : X) :
    2 * ∑ i, sumAt i x y u v = 3 * pair x y u v := by
  by_cases h : x=y
  · subst y
    by_cases g : u=v
    · subst v
      exact two_diag x u
    have he : ¬ Same x x u v := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact g rfl
    simp [pair_zero he,sumAt,Fintype.sum_bool,diag,fun i => off i u v g]
  by_cases g : u=v
  · subst v
    have he : ¬ Same x y u u := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact h rfl
    simp [pair_zero he,sumAt,Fintype.sum_bool,diag,fun i => off i x y h]
  exact two_off x y u v h g

def table : Table X (X × Bool) where
  entry i := M i.1 i.2
  covers _ _ := True
  good i := good _ _
  coeff := by
    intro x y u v
    rw [Fintype.sum_prod_type,pick_yes trivial,mul_one]
    simpa [X,sumAt] using coeff x y u v

theorem two : Achieves 3 2 := by
  apply Witness.achieves (by decide)
  exact ⟨X × Bool,inferInstance,table,fun i => sparse _ _,fun _ _ => True.intro,
    by simp [X]⟩

end Qutrit

end SparseWH
