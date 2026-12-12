import SmallCoupling.Dirac
import SmallCoupling.Morph
import SmallCoupling.Physical

/-! Integral spectrum of the physical number operator in any finite CAR family. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

namespace Modes

variable {ι : Type} [DecidableEq ι] (R : Modes ι V)

def occupied (i : ι) := star (R.m i)*R.m i

theorem occupied_self (i : ι) : star (R.occupied i) = R.occupied i := by
  rw [occupied,star_mul,star_star]

theorem occupied_square (i : ι) : R.occupied i * R.occupied i = R.occupied i := by
  have t : R.m i * star (R.m i) = 1 - star (R.m i)*R.m i :=
    eq_sub_iff_add_eq.mpr (R.same i)
  rw [occupied,mul_assoc,← mul_assoc (R.m i),t,sub_mul,one_mul,mul_assoc (star (R.m i)),
    ac_nil (R.mm _ _),mul_zero,sub_zero]

theorem occupied_mode (i j : ι) :
    comm (R.occupied i) (R.m j) = if j=i then -R.m j else 0 := by
  rw [occupied,comm_ac,R.mm,ac_symm (star _) (R.m _),R.md]
  split_ifs with h
  · subst i
    simp
  simp

theorem occupied_swap (i j : ι) : R.occupied i * R.occupied j = R.occupied j * R.occupied i := by
  by_cases e : j=i
  · rw [e]
  have b : R.occupied i * R.m j = R.m j * R.occupied i :=
    sub_eq_zero.mp ((R.occupied_mode _ _).trans (if_neg e))
  have a := congrArg star b
  rw [star_mul,star_mul,R.occupied_self] at a
  change R.occupied i * (star (R.m j)*R.m j) = star (R.m j)*R.m j*R.occupied i
  rw [← mul_assoc,← a,mul_assoc,b,mul_assoc]

theorem count_eigen {v : V} (hv : v ≠ 0) {z : ℂ} (s : Finset ι)
    (h : (∑ i ∈ s, R.occupied i) v = z • v) :
    ∃ k : ℕ, k ≤ s.card ∧ z = k := by
  induction s using Finset.induction_on generalizing v z with
  | empty =>
    simp only [Finset.sum_empty,zero_apply] at h
    exact ⟨0,le_rfl,by rw [Nat.cast_zero]; exact (smul_eq_zero.mp h.symm).resolve_right hv⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_apply] at h
    rw [Finset.card_insert_of_not_mem hi]
    by_cases w : R.occupied i v = 0
    · rw [w,zero_add] at h
      obtain ⟨k,d,f⟩ := ih hv h
      exact ⟨k,d.trans (Nat.le_succ _),f⟩
    have e : (∑ j ∈ s, R.occupied j) (R.occupied i v) = (z-1) • R.occupied i v := by
      have t := congrArg (R.occupied i) h
      have c : R.occupied i * (∑ j ∈ s, R.occupied j) =
          (∑ j ∈ s, R.occupied j) * R.occupied i := by
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => R.occupied_swap _ _
      rw [map_add,← mul_apply,R.occupied_square,← mul_apply,c,mul_apply,map_smul] at t
      rw [sub_smul,one_smul,eq_sub_iff_add_eq,add_comm]
      exact t
    obtain ⟨k,d,f⟩ := ih w e
    exact ⟨k+1,Nat.succ_le_succ d,by push_cast; exact (sub_eq_iff_eq_add.mp f)⟩

variable [Fintype ι]

def number := ∑ i, R.occupied i

theorem number_self : star R.number = R.number := by simp [number,star_sum,R.occupied_self]

theorem number_mode (i : ι) : comm R.number (R.m i) = -R.m i := by
  simp [number,comm_sum_left,R.occupied_mode]

theorem number_star (i : ι) : comm R.number (star (R.m i)) = star (R.m i) := by
  have t := congrArg star (R.number_mode i)
  rw [comm,star_sub,star_mul,star_mul,R.number_self,star_neg,← neg_sub,neg_inj] at t
  exact t

end Modes
end SmallCoupling
