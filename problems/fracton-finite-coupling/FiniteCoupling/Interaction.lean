import FiniteCoupling.Ising
import FiniteCoupling.Penalty

/-! The interaction on the residual modes. We characterize it by its
double derivatives in the three families of creation operators. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

abbrev Free (I J : Type) := Option (I ⊕ J)

def left {I J : Type} (i : I) : Free I J := some (.inl i)
def right {I J : Type} (j : J) : Free I J := some (.inr j)

variable {V I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

namespace Clifford
variable (F : Clifford V (Free I J)) (w : I → J → ℝ)

def edgeEnergy (i : I) (j : J) : Op V :=
  (w i j : ℂ) • F.equalBits (left i) (right j)

def secondMap (k l : Free I J) : Op V →ₗ[ℂ] Op V where
  toFun T := F.second T k l
  map_add' x y := by unfold second ac br; noncomm_ring
  map_smul' t x := by
    change ac (br (t • x) _) _ = t • _
    rw [show br (t • x) (F.c k) = t • br x (F.c k) by
      simp only [br,smul_mul_assoc,mul_smul_comm,smul_sub],ac_scalar_left]
    rfl

variable [Fintype I] [Fintype J]

def interaction := ∑ i, ∑ j, F.edgeEnergy w i j

theorem interaction_self : star (F.interaction w) = F.interaction w := by
  simp only [interaction,edgeEnergy,star_sum,star_smul,F.eq_self]
  simp

theorem interaction_flip : F.flip (F.interaction w) = F.interaction w := by
  simp only [interaction,edgeEnergy,map_sum,F.flip_scalar,F.eq_flip]
  simp

theorem interaction_even : br (F.interaction w) F.parity = 0 := by
  rw [br_zero_iff,interaction,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [edgeEnergy,smul_mul_assoc,mul_smul_comm,(br_zero_iff _ _).mp (F.eq_even _ _)]

theorem interaction_second (k l : Free I J) :
    F.second (F.interaction w) k l =
      ∑ i, ∑ j, (w i j:ℂ) • F.second (F.equalBits (left i) (right j)) k l := by
  change F.secondMap k l (F.interaction w) = _
  simp only [interaction,edgeEnergy,map_sum,map_smul]
  rfl

theorem interaction_none (k : Free I J) :
    F.second (F.interaction w) none k = 0 := by
  rw [F.interaction_second]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [F.eq_second_else (by simp [left]) (by simp [right]),smul_zero]

theorem interaction_same_left (a b : I) :
    F.second (F.interaction w) (left a) (left b) = 0 := by
  rw [F.interaction_second]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = a
  · subst i
    by_cases h' : a = b
    · subst b; rw [F.second_diag,smul_zero]
    · rw [F.second_swap,F.eq_second_else (by simpa [left] using h') (by simp [right,left]),
        neg_zero,smul_zero]
  · rw [F.eq_second_else (by simpa [left] using h) (by simp [right,left]),smul_zero]

theorem interaction_same_right (a b : J) :
    F.second (F.interaction w) (right a) (right b) = 0 := by
  rw [F.interaction_second]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = a
  · subst j
    by_cases h' : a = b
    · subst b; rw [F.second_diag,smul_zero]
    · rw [F.second_swap,F.eq_second_else (by simp [left,right]) (by simpa [right] using h'),
        neg_zero,smul_zero]
  · rw [F.eq_second_else (by simp [left,right]) (by simpa [right] using h),smul_zero]

theorem interaction_edge (a : I) (b : J) :
    F.second (F.interaction w) (left a) (right b) =
      (2*(w a b:ℂ)) • (F.c (left a) * F.c (right b)) := by
  classical
  rw [F.interaction_second,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [F.eq_second (by simp [left,right]),smul_smul,mul_comm]
    · intro j _ hj
      rw [F.second_swap,F.eq_second_else (by simp [left,right]) (by simpa [right] using hj),
        neg_zero,smul_zero]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [F.eq_second_else (by simpa [left] using hi) (by simp [right,left]),smul_zero]
  · simp

end Clifford
end FiniteCoupling
