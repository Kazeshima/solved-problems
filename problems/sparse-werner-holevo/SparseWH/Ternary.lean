import SparseWH.Tone

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

namespace Tone

variable (P : Light V)

def field (h : X) (k : K V) : Mat (X × V) := fun x y =>
  if x.1=y.1 then wave h x.1 * tone P k x.2 y.2 else 0

def covers (x y : X × V) := x.1=y.1 ∧ P.M x.2 y.2 ≠ 0

theorem field_good (h k) : Good (field P h k) := by
  constructor
  · intro a b
    by_cases hn : a.1=b.1
    · simp [field,hn,(tone_good P k).symm a.2 b.2]
    simp [field,hn,Ne.symm hn]
  rintro ⟨i,a⟩ ⟨j,c⟩
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · by_cases hij : i=j
    · subst j
      simp only [field, ↓reduceIte,Prod.mk.injEq,true_and]
      rw [← (tone_good P k).gram a c]
      refine sum_congr rfl fun b _ => ?_
      rw [map_mul,mul_mul_mul_comm,wave]
      rw [show (root 3^h.val)^i.val * conj ((root 3^h.val)^i.val) = 1 from one h i,one_mul]
    simp [field,hij,Ne.symm hij]
  · intro l _ hl
    simp [field,Ne.symm hl]
  simp

theorem field_sparse (h k) : Sparse 2 (field P h k) := by
  rintro ⟨j,x⟩
  rw [width,Fintype.sum_prod_type,sum_eq_single j]
  · refine le_trans ?_ (P.sparse x)
    refine sum_le_sum fun y _ => ?_
    by_cases hz : P.M x y = 0
    · simp [field,tone,hz]
    simp [hz]
    split <;> decide
  · intro l _ hl
    simp [field,Ne.symm hl]
  simp

theorem field_vanish (h : X) (x y : X × V) : ∑ k, field P h k x y = 0 := by
  by_cases hx : x.1=y.1
  · simp [field,hx,←mul_sum,vanish]
  simp [field,hx]

theorem field_coeff (x y u v : X × V) :
    2 * (∑ h, ∑ k, field P h k x y * conj (field P h k u v)) =
      (3 : ℂ) * length V * pick (covers P x y) * pair x y u v := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rcases u with ⟨l,c⟩
  rcases v with ⟨m,d⟩
  by_cases hij : i=j
  · subst j
    by_cases hlm : l=m
    · subst m
      have hh (h : X) (k : K V) :
          field P h k (i,a) (i,b) * conj (field P h k (l,c) (l,d)) =
          (wave h i * conj (wave h l)) * (tone P k a b * conj (tone P k c d)) := by
        simp only [field,↓reduceIte,map_mul]
        ring
      simp_rw [hh]
      rw [show (∑ h, ∑ k, (wave h i * conj (wave h l)) *
          (tone P k a b * conj (tone P k c d))) =
          (∑ h, wave h i * conj (wave h l)) * ∑ k, tone P k a b * conj (tone P k c d)
          from by simp only [← mul_sum, ← sum_mul]]
      have hw : (∑ h, wave h i * conj (wave h l)) = (3:ℂ)*pick (i=l) := by
        simpa [wave,Fin.ext_iff] using harmonic i.isLt l.isLt
      rw [hw,mul_left_comm,scalar]
      by_cases hil : i=l
      · subst l
        simp [covers,pair]
        ring
      simp [pair,hil]
    simp [field,pair,hlm,Ne.symm hlm]
    all_goals by_cases hi : i=l <;> simp_all [pair]
  simp [field,covers,hij]

end Tone

end Triad

end SparseWH
