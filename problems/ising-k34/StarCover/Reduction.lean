import StarCover.Terminal
import StarCover.Angle

/-!
Comparison on a triangle. The data are ordinary response inequalities
on the six-site model, either with the opposite edge deleted or with it
retained. In the first family both adjacent fields decrease in tandem.
-/

namespace StarCover
noncomputable section
namespace View
open Set

def deleted (F : View) (s v : ℝ) :=
  F.mag (1+s*v^2) (v*(1-s)) (v*(1-s)) (s+v^2)

def retained (F : View) (t : ℝ) := F.mag 1 t t (t^2)

structure Compared (F H : View) (t s : ℝ) : Prop where
  plain : F.Ordered H 1 0 0 0
  family : ∀ v ∈ Icc 0 t, F.Ordered H (1+s*v^2) (v*(1-s)) (v*(1-s)) (s+v^2)
  floor : ∀ v ∈ Icc 0 t, t ≤ F.deleted s v
  both : F.Ordered H 1 t t (t^2)
  left : F.Ordered H 1 t 0 0
  right : F.Ordered H 1 0 t 0
  both_ge : F.deleted s t ≤ F.retained t
  left_ge : F.deleted s t ≤ F.mag 1 t 0 0
  right_ge : F.deleted s t ≤ F.mag 1 0 t 0

variable {F H : View} {t s : ℝ}

theorem Compared.cont (h : F.Compared H t s) :
    ContinuousOn (F.deleted s) (Icc 0 t) := by
  have ha : Continuous (fun v : ℝ => 1+s*v^2) :=
    continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  have hb : Continuous (fun v : ℝ => v*(1-s)) := continuous_id.mul continuous_const
  have hc : Continuous (fun v : ℝ => s+v^2) := continuous_const.add (continuous_id.pow 2)
  have hn : Continuous (fun v => F.marked (1+s*v^2) (v*(1-s)) (v*(1-s)) (s+v^2)) :=
    (((ha.mul continuous_const).add (hb.mul continuous_const)).add
      (hb.mul continuous_const)).sub (hc.mul continuous_const)
  have hd : Continuous (fun v => F.weight (1+s*v^2) (v*(1-s)) (v*(1-s)) (s+v^2)) :=
    ((ha.add (hb.mul continuous_const)).add (hb.mul continuous_const)).add
      (hc.mul continuous_const)
  exact hn.continuousOn.div hd.continuousOn (fun v hv => (h.family v hv).base.ne')

variable (hi : F.i.first ≤ H.i.first) (hj : F.j.first ≤ H.j.first)
  (hk : F.k.first ≤ H.k.first)

theorem Compared.both_test (h : F.Compared H t s) (ht : 0 < t) :
    Test (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk) 1 (F.retained t*t) t (F.retained t) (1/t) := by
  have h1 := (h.both.symmetric hi hj hk).scale (one_div_pos.mpr ht)
  have he : 1/t*t = 1 := one_div_mul_cancel ht.ne'
  have he' : 1/t*t^2 = t := by rw [sq,← mul_assoc,he,one_mul]
  rw [he,mul_left_comm _ (F.mag ..),he',mul_left_comm _ (F.mag ..),he,mul_one,mul_one] at h1
  exact h1

theorem Compared.unary_test (h : F.Compared H t s) (ht : 0 < t) :
    Test (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk) 1 0 0 (F.deleted s t) (2/t) :=
  h.left.separate hi hj hk h.right ht h.left_ge h.right_ge

theorem Compared.ray_test (h : F.Compared H t s) (v : ℝ) (hv : v ∈ Ioc 0 t) :
    Test (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk) (v*(1-s)) (F.deleted s v*(s+v^2))
        (s+v^2) (F.deleted s v*(v*(1-s))) (1+s*v^2) :=
  (h.family v ⟨hv.1.le,hv.2⟩).symmetric hi hj hk

theorem width_ge (hs : 0 < s) (hl : s < 1) (ht : 0 < t) : t ≤ width s t := by
  rw [width,le_div_iff₀ (mul_pos ht (sub_pos.mpr hl))]
  linarith only [hs,mul_pos hs (pow_pos ht 2)]

theorem unary_price (ht : 0 < t) (hb : 1 ≤ 8*t^2) : 2/t ≤ Real.sqrt 32 := by
  rw [div_le_iff₀ ht]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 32)]
  linarith

theorem both_price (ht : 157/800 ≤ t) : 1/t ≤ t + Real.sqrt 32 := by
  have ht' : 0 < t := by linarith
  have h : (1:ℝ)/t ≤ 26/5 := (div_le_iff₀ ht').mpr (by linarith)
  have he : (26/5:ℝ) ≤ Real.sqrt 32 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Construction of a row from response data. This uses only the
base magnetization for the upper estimate when the angle is small. -/
theorem Compared.row (h : F.Compared H t s)
    (ht : 157/800 ≤ t) (hs : 0 < s) (hl : s < 1)
    (hb : 8*t^2 < 1 → t*F.retained t < 2) :
    ∃ R : Row t (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk), R.s = s := by
  have tp : 0 < t := by linarith
  have hw := width_ge hs hl tp
  rcases lt_or_ge (8*t^2) 1 with hm|hm
  · exact ⟨⟨s,hs,hl,ht,F.deleted s,h.cont,h.floor,h.ray_test hi hj hk,
      t,F.retained t,1/t,tp.le,hw,h.both_ge,both_price ht,
      by rw [mul_comm]; exact hb hm, h.both_test hi hj hk tp⟩,rfl⟩
  · exact ⟨⟨s,hs,hl,ht,F.deleted s,h.cont,h.floor,h.ray_test hi hj hk,
      0,F.deleted s t,2/t,le_rfl,tp.le.trans hw,le_rfl,
      by rw [zero_add]; exact unary_price tp hm,
      by rw [mul_zero]; norm_num, by rw [mul_zero]; exact h.unary_test hi hj hk tp⟩,rfl⟩

end View
end
end StarCover
