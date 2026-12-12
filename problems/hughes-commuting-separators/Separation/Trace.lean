import Separation.Continuants
import Separation.Quadratic
import Separation.Singular

/-!
# Rigidity from two trace equalities

Two distinct positive powers suffice. The proof uses only integer
identities for matrices and an elementary descent.
-/

namespace Hughes.Separation.M
variable {T X Y : M} {i j : Nat}

theorem coefficients_zero (u v r s d e : Int)
    (hu : 0 < u) (hr : 0 < r) (h : 0 < u*s-v*r)
    (h₁ : u*(u*d-v*e)=0) (h₂ : r*(r*d-s*e)=0) : d=0 ∧ e=0 := by
  have h₃ := (Int.mul_eq_zero.mp h₁).resolve_left (ne_of_gt hu)
  have h₄ := (Int.mul_eq_zero.mp h₂).resolve_left (ne_of_gt hr)
  have hd : (u*s-v*r)*d=0 := by
    calc
      _ = s*(u*d-v*e)-v*(r*d-s*e) := by ring
      _ = 0 := by simp [h₃,h₄]
  have he : (u*s-v*r)*e=0 := by
    calc
      _ = r*(u*d-v*e)-u*(r*d-s*e) := by ring
      _ = 0 := by simp [h₃,h₄]
  exact ⟨(Int.mul_eq_zero.mp hd).resolve_left (ne_of_gt h),
    (Int.mul_eq_zero.mp he).resolve_left (ne_of_gt h)⟩

theorem trace_rigid (hd : T.det=1) (ht : 2<T.tr) (hi : 0<i) (hj : 0<j)
    (h₁ : tr (X*power T i*Y*(power T i).adj)=tr (X*Y))
    (h₂ : tr (X*power T (i+j)*Y*(power T (i+j)).adj)=tr (X*Y)) :
    X*T=T*X ∨ Y*T=T*Y := by
  have h₃ : D (power T i) X Y=0 := by rw [D_eq (power_det hd _),h₁,sub_self]
  have h₄ : D (power T (i+j)) X Y=0 := by rw [D_eq (power_det hd _),h₂,sub_self]
  rw [power_linear hd,D_linear] at h₃ h₄
  have hm : 0 < (coef T.tr i).1*(coef T.tr (i+j)).2 -
      (coef T.tr i).2*(coef T.tr (i+j)).1 := by
    rw [coef_minor]
    exact coef_positive ht j hj
  obtain ⟨hD,hE⟩ := coefficients_zero _ _ _ _ _ _ (coef_positive ht i hi)
    (coef_positive ht (i+j) (by omega)) hm h₃ h₄
  have hdet := quadratic T X Y
  simp only [hD,hE,mul_zero,add_zero,sub_zero] at hdet
  exact (Int.mul_eq_zero.mp hdet).imp (singular ht hd) (singular ht hd)

end Hughes.Separation.M
