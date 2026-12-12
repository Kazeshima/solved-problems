import SmallCoupling.Dirac

/-! Implement particle-hole conjugation of two modes by a pair of Majorana factors. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

omit [CompleteSpace V] in
theorem ac_neg_iff {a b : Op V} : ac a b = 0 ↔ a*b = -(b*a) :=
  eq_neg_iff_add_eq_zero.symm

omit [CompleteSpace V] in
theorem ac_sub {a b c : Op V} : ac (a-b) c = ac a c - ac b c := by
  unfold ac
  noncomm_ring

def axis (a b : Op V) := (a-star a)*(b+star b)

structure PairOK (a b : Op V) : Prop where
  aa : ac a a = 0
  bb : ac b b = 0
  ab : ac a b = 0
  ad : ac a (star a) = 1
  bd : ac b (star b) = 1
  ab' : ac a (star b) = 0
  ba' : ac b (star a) = 0

namespace PairOK

variable {a b : Op V} (h : PairOK a b)
include h

theorem minus : (a-star a)*(a-star a) = -1 := by
  rw [sub_mul,mul_sub,mul_sub,ac_nil h.aa,ac_nil (ac_star_zero h.aa),← h.ad]
  unfold ac
  abel

theorem plus : (b+star b)*(b+star b) = 1 := by
  rw [add_mul,mul_add,mul_add,ac_nil h.bb,ac_nil (ac_star_zero h.bb),zero_add,add_zero]
  exact h.bd

theorem opposite : (a-star a)*(b+star b) = -((b+star b)*(a-star a)) := by
  rw [← ac_neg_iff,ac_sub,ac_add_right,ac_add_right,h.ab,h.ab',ac_symm (star a) b,
    h.ba',ac_star_zero h.ab,zero_add,zero_sub,neg_zero]

theorem self : star (axis a b) = axis a b := by
  rw [axis,star_mul,star_add,star_sub,star_star,star_star,add_comm,← neg_sub a (star a),
    mul_neg,← h.opposite]

theorem square : axis a b * axis a b = 1 := by
  rw [axis,mul_assoc,← mul_assoc (b+star b),neg_eq_iff_eq_neg.mp h.opposite.symm,
    neg_mul,mul_assoc _ (b+star b),h.plus,mul_one,mul_neg,h.minus,neg_neg]

theorem first : axis a b * a = star a * axis a b := by
  have t : (b+star b)*a = -(a*(b+star b)) := by
    rw [← ac_neg_iff,ac_symm,ac_add_right,h.ab,h.ab',zero_add]
  rw [axis,mul_assoc,t,mul_neg,← mul_assoc,← mul_assoc,sub_mul,mul_sub,
    ac_nil h.aa,ac_nil (ac_star_zero h.aa),zero_sub,sub_zero,neg_mul,neg_neg]

theorem second : axis a b * b = -(star b) * axis a b := by
  have t : -(star b)*(a-star a) = (a-star a)*star b := by
    rw [neg_mul,eq_comm,← ac_neg_iff,ac_sub,h.ab',ac_star_zero h.ab,sub_zero]
  rw [axis,mul_assoc,← mul_assoc (-(star b)),t,mul_assoc,add_mul,mul_add (star b),
    ac_nil h.bb,ac_nil (ac_star_zero h.bb),zero_add,add_zero]

end PairOK

omit [CompleteSpace V] in
theorem commute_pair {a b c : Op V} (h : ac a c = 0) (t : ac b c = 0) :
    (a*b)*c = c*(a*b) := by
  rw [mul_assoc,ac_neg_iff.mp t,mul_neg,← mul_assoc,ac_neg_iff.mp h,
    neg_mul,neg_neg,mul_assoc]

theorem axis_off {a b c : Op V} (h : ac a c = 0) (t : ac b c = 0)
    (u : ac c (star a) = 0) (v : ac c (star b) = 0) :
    axis a b * c = c * axis a b := by
  apply commute_pair
  · rw [ac_sub,ac_symm (star a) c,h,u,sub_zero]
  · rw [ac_add_left,ac_symm (star b) c,t,v,zero_add]

end SmallCoupling
