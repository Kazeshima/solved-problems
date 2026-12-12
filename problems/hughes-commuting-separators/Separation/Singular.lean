import Separation.Integral
import Separation.Matrix

/-!
# Integral hyperbolic matrices have no rational invariant line

A singular bracket has image invariant under T. Each column would
yield an integral solution of the quadratic form, so both vanish.
-/

namespace Hughes.Separation.M
variable {X T : M}

theorem no_line (ht : 2 < T.tr) (hd : T.det=1) (x y : Int)
    (h : x*(T.c*x+T.d*y)-y*(T.a*x+T.b*y)=0) : x=0 ∧ y=0 := by
  constructor
  · apply integral_zero (n:=T.a*x+T.b*y) ht
    have hh : x*x*T.det + (T.a*x+T.b*y)*(T.a*x+T.b*y) - T.tr*x*(T.a*x+T.b*y) =
        -T.b*(x*(T.c*x+T.d*y)-y*(T.a*x+T.b*y)) := by
      unfold det tr
      ring
    rw [h,hd,mul_one,mul_zero] at hh
    omega
  · apply integral_zero (n:=T.c*x+T.d*y) ht
    have hh : y*y*T.det + (T.c*x+T.d*y)*(T.c*x+T.d*y) - T.tr*y*(T.c*x+T.d*y) =
        T.c*(x*(T.c*x+T.d*y)-y*(T.a*x+T.b*y)) := by
      unfold det tr
      ring
    rw [h,hd,mul_one,mul_zero] at hh
    omega

theorem intertwine (X T : M) : T*bracket X T = bracket X T*T.adj := by
  apply ext <;> simp [bracket,sub,adj] <;> ring

theorem singular (ht : 2 < T.tr) (hd : T.det=1) (h : det (bracket X T)=0) :
    X*T=T*X := by
  let K := bracket X T
  have he : T*K=K*T.adj := intertwine X T
  have h₁ : K.a*(T*K).c-K.c*(T*K).a=0 := by
    rw [he]
    calc
      _ = -T.c*K.det := by simp [adj,det]; ring
      _ = 0 := by change -T.c*det (bracket X T)=0; rw [h,mul_zero]
  have h₂ : K.b*(T*K).d-K.d*(T*K).b=0 := by
    rw [he]
    calc
      _ = T.b*K.det := by simp [adj,det]; ring
      _ = 0 := by change T.b*det (bracket X T)=0; rw [h,mul_zero]
  obtain ⟨ha,hc⟩ := no_line ht hd K.a K.c h₁
  obtain ⟨hb,hd'⟩ := no_line ht hd K.b K.d h₂
  exact ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc) (sub_eq_zero.mp hd')

end Hughes.Separation.M
