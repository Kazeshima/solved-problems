import WernerHolevo.Autocorrelation

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

variable {r : ℕ} {x : ℕ → ℝ}

theorem double_inj (a b : D r) (h : a+a=b+b) : a=b := by
  let c := (↑(r+1) : D r)
  have hc : c+c=1 := by
    unfold c
    rw [← Nat.cast_add,show r+1+(r+1)=2*r+1+1 by omega,Nat.cast_add,ZMod.natCast_self]
    simp
  have move (d : D r) : c*(d+d)=d := by rw [mul_add,← add_mul,hc,one_mul]
  have e := congrArg (c * ·) h
  simpa only [move] using e

theorem same_from_sum (a b c d : D r) (hs : a+b=c+d)
    (he : radius (a-b)=radius (c-d)) : Same a b c d := by
  rcases (corresponding _ _).mp he with he|he
  · have hac : a=c := double_inj _ _ (by linear_combination hs + he)
    exact Or.inl ⟨hac,add_left_cancel (by rw [← hac] at hs; exact hs)⟩
  have had : a=d := double_inj _ _ (by linear_combination hs + he)
  subst d
  rw [add_comm c a] at hs
  exact Or.inr ⟨rfl,add_left_cancel hs⟩

theorem Root.basis_diagonal (h : Root r x) (a b : D r) :
    2 * ∑ i : Half r, warped x i (radius (a-b)) * conj (warped x i (radius (a-b))) =
      pair a b a b := by
  have hc := h.column (radius (a-b))
  rw [weight] at hc
  rw [pair_self]
  by_cases hab : a=b
  · rw [if_pos ((radius_zero _).mpr (sub_eq_zero.mpr hab)),one_mul] at hc
    rw [hc,pick_yes hab]
    norm_num
  rw [pick_no hab,add_zero]
  rwa [if_neg (mt (radius_zero _).mp (sub_ne_zero.mpr hab))] at hc

theorem Root.basis (h : Root r x) (a b c d : D r) (hs : a+b=c+d) :
    2 * ∑ i : Half r, warped x i (radius (a-b)) * conj (warped x i (radius (c-d))) =
      pair a b c d := by
  by_cases he : radius (a-b) = radius (c-d)
  · rcases same_from_sum _ _ _ _ hs he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.basis_diagonal a b
    rw [← he,pair_swap]
    exact h.basis_diagonal a b
  have hn : ¬ Same a b c d := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact he rfl
    exact he ((corresponding _ _).mpr (Or.inr (neg_sub _ _).symm))
  rw [h.distinct _ _ he,mul_zero,pair_zero hn]

def wave (j : Fin (n r)) (a : D r) := (root (n r)^j.val)^a.val

theorem wave_unit (j : Fin (n r)) (a : D r) : UnitPhase (wave j a) :=
  ((unitRoot (Nat.ne_zero_of_lt j.isLt)).pow _).pow _

theorem wave_add (j : Fin (n r)) (a b : D r) :
    wave j (a+b) = wave j a * wave j b := by
  let u := root (n r)^j.val
  have hu : u ^ n r = 1 := by
    rw [show u = _ from rfl,pow_right_comm,
      (primitive (Nat.ne_zero_of_lt j.isLt)).pow_eq_one,one_pow]
  unfold wave
  rw [ZMod.val_add,← pow_add]
  conv => rhs; rw [← Nat.mod_add_div (a.val+b.val) (n r)]
  change u^_ = u^_
  rw [pow_add,pow_mul,hu,one_pow,mul_one]

def vertex (x : ℕ → ℝ) (i : Half r) (j : Fin (n r)) (a : D r) :=
  wave j a * chirp x i (2*a^2)

def family (x : ℕ → ℝ) (ij : Half r × Fin (n r)) (a b : D r) :=
  kernel x ij.1 (a-b) * vertex x ij.1 ij.2 a * vertex x ij.1 ij.2 b

theorem Root.folded (h : Root r x) (hr : 0 < r)
    (i : Half r) (j : Fin (n r)) (a b : D r) :
    family x (i,j) a b =
      (warped x i (radius (a-b)) * chirp x i ((a+b)^2)) * wave j (a+b) := by
  rw [family,h.warp_eq,wave_add]
  simp only [vertex]
  have hc : chirp x i ((a-b)^2) * chirp x i ((a+b)^2) =
      chirp x i (2*a^2) * chirp x i (2*b^2) := by
    rw [← h.chirp_add hr,← h.chirp_add hr,show (a-b)^2+(a+b)^2=2*a^2+2*b^2 by ring]
  linear_combination -kernel x i (a-b)*wave j a*wave j b * hc

end Small

end WernerHolevo
