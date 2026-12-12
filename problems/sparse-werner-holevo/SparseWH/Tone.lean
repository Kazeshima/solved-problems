import SparseWH.Batch
import SparseWH.Light

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

abbrev X := Fin 3
abbrev length (V : Type) [Fintype V] := Fintype.card V + 1
abbrev K (V : Type) [Fintype V] := Fin (length V)

variable {V W R I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I]

/-! Frequency zero in the second variable is reserved for the triangle.
    Shifting the external labels by one makes the two blocks orthogonal. -/
namespace Tone

variable (P : Light V)

def wave (x y : X) := (root 3 ^ x.val)^y.val

def tone (k : K V) (x y : V) := P.M x y * (root (length V) ^ k.val)^(P.freq x y+1)

theorem one (x y : X) : UnitPhase (wave x y) :=
  ((unitRoot (by decide : 3 ≠ 0)).pow _).pow _

theorem tone_good (k : K V) : Good (V := V) (tone P k) := by
  constructor
  · intro a b
    rw [tone,tone,P.symm a b,P.swap a b]
  intro a c
  have hu := (unitRoot (show length V ≠ 0 by simp [length])).pow k.val
  rw [← P.gram _ hu]
  exact sum_congr rfl fun b _ => by
    rw [tone,tone,pow_succ,pow_succ,← mul_assoc,← mul_assoc (P.M c b),hu.scale]

theorem vanish (x y : V) : ∑ k : K V, tone P k x y = 0 := by
  by_cases hx : P.M x y ≠ 0
  · have hl : P.freq x y + 1 < length V := Nat.succ_lt_succ (P.bound _ _ hx)
    have he := harmonic hl (Nat.zero_lt_succ _)
    simp only [pow_zero,map_one,mul_one,pick_no (Nat.succ_ne_zero _),mul_zero] at he
    simp only [tone,← mul_sum,he,mul_zero]
  simp [tone,not_ne_iff.mp hx]

theorem scalar (a b c d : V) :
    2 * ∑ k, tone P k a b * conj (tone P k c d) =
      length V * pick (P.M a b ≠ 0) * pair a b c d := by
  by_cases ha : P.M a b ≠ 0
  · by_cases hc : P.M c d ≠ 0
    · have h (k : K V) :
          tone P k a b * conj (tone P k c d) =
          P.M a b * conj (P.M c d) *
            (((root (length V))^k.val)^(P.freq a b+1) *
              conj (((root (length V))^k.val)^(P.freq c d+1))) := by
        rw [tone,tone,map_mul,mul_mul_mul_comm]
      simp_rw [h]
      have h1 : P.freq a b + 1 < length V := Nat.succ_lt_succ (P.bound _ _ ha)
      have h2 : P.freq c d + 1 < length V := Nat.succ_lt_succ (P.bound _ _ hc)
      rw [← mul_sum,harmonic h1 h2,pick_yes ha,mul_one]
      by_cases he : Same a b c d
      · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [pick_yes rfl,mul_one,pair_self,← P.weight a b ha]
          ring
        rw [P.symm b a,P.swap b a,pick_yes rfl,mul_one,pair_swap,pair_self,← P.weight a b ha]
        ring
      rw [pair_zero he,pick_no (show P.freq a b + 1 ≠ P.freq c d + 1 from
        fun g => he (P.inject _ _ _ _ ha hc (Nat.add_right_cancel g)))]
      ring
    have hh : ¬ Same a b c d := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hc ha
      · rw [P.symm a b] at ha
        exact hc ha
    simp [tone,not_ne_iff.mp hc,pair_zero hh]
  simp [tone,not_ne_iff.mp ha]

end Tone

end Triad

end SparseWH
