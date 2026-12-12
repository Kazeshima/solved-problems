import WernerHolevo.SmallGram
import WernerHolevo.Gauge

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

variable {r : ℕ} {x : ℕ → ℝ}

def cast (r : ℕ) : Fin (n r) ≃ D r where
  toFun j := ↑j.val
  invFun x := ⟨x.val,ZMod.val_lt x⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv x := ZMod.natCast_zmod_val x

theorem kernel_neg (x : ℕ → ℝ) (i : Half r) (d : D r) :
    kernel x i (-d) = kernel x i d := by rw [kernel,radius_neg]; rfl

theorem kernel_cast (x : ℕ → ℝ) (i : Half r) (j : ℕ) :
    kernel x i (j : D r) = read x (K r i.val (digit r j)) := by
  rw [kernel,radius_cast]

def autoSum (x : ℕ → ℝ) (i : Half r) (d : D r) :=
  ∑ j : D r, kernel x i (j+d) * conj (kernel x i j)

theorem auto_real (x : ℕ → ℝ) (i : Half r) (d : D r) :
    conj (autoSum x i d) = autoSum x i d := by
  rw [autoSum,map_sum]
  apply Fintype.sum_equiv (Equiv.subLeft (-d))
  intro j
  change _ = kernel x i (-d-j+d) * conj (kernel x i (-d-j))
  rw [show -d-j+d = -j by abel,show -d-j = -(j+d) by abel,kernel_neg,kernel_neg,
    map_mul,starRingEnd_self_apply,mul_comm]

theorem auto_neg (x : ℕ → ℝ) (i : Half r) (d : D r) :
    autoSum x i (-d) = autoSum x i d := by
  unfold autoSum
  apply Fintype.sum_equiv (Equiv.neg _)
  intro j
  change _ = kernel x i (-j+d) * conj (kernel x i (-j))
  rw [show -j+d = -(j + -d) by abel,kernel_neg,kernel_neg]

theorem Root.zero_corr (h : Root r x) (i : Half r) (j : ℕ) (hj : j < r) :
    autoSum x i (↑(j+1) : D r) = 0 := by
  have ht := h.parts.1.1.2
  unfold auto at ht
  have hu := seq_true (seq_true ht i.val i.isLt) j hj _ List.mem_cons_self
  simp only [corr,seq_eval,eval_rdot] at hu
  apply Complex.ext
  · rw [autoSum,← (cast r).sum_comp (fun a =>
      kernel x i (a+↑(j+1)) * conj (kernel x i a)),Complex.re_sum,Complex.zero_re]
    simpa only [cast,Equiv.coe_fn_mk,← Nat.cast_add,kernel_cast] using hu
  have h' := congrArg Complex.im (auto_real x i (↑(j+1) : D r))
  rw [Complex.conj_im] at h'
  rw [Complex.zero_im]
  linarith

theorem Root.off (h : Root r x) (i : Half r) {d : D r} (hd : d ≠ 0) : autoSum x i d = 0 := by
  have hi : (radius d).val ≠ 0 := mt (radius_zero d).mp hd
  have hb : (radius d).val < r+1 := (radius d).isLt
  have hz := h.zero_corr i ((radius d).val-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hz
  rcases sign d with k|k
  · rwa [k] at hz
  rwa [k,auto_neg] at hz

theorem Root.on (h : Root r x) (hr : 0 < r) (i : Half r) : autoSum x i 0 = 1 := by
  rw [autoSum]
  simp only [add_zero]
  have hw (a : D r) :
      warped x i (radius a) * conj (warped x i (radius a)) =
        kernel x i a * conj (kernel x i a) := by
    rw [h.warp_eq,(h.chirp_unit hr _ _).scale]
  simp_rw [← hw]
  rw [sum_radius (fun j => warped x i j * conj (warped x i j))]
  exact h.norm i

theorem Root.circulant (h : Root r x) (hr : 0 < r) (i : Half r) :
    Good (V := D r) (fun a b => kernel x i (a-b)) where
  symm a b := by rw [← neg_sub a b,kernel_neg]
  gram a c := by
    have hg : autoSum x i (a-c) = pick (a=c) := by
      by_cases hac : a=c
      · rw [hac,sub_self,h.on hr,pick_yes rfl]
      rw [h.off i (sub_ne_zero.mpr hac),pick_no hac]
    rw [← hg,autoSum]
    apply Fintype.sum_equiv (Equiv.subLeft c)
    intro b
    change _ = kernel x i (c-b+(a-c)) * conj (kernel x i (c-b))
    rw [show c-b+(a-c)=a-b by abel]

end Small

end WernerHolevo
