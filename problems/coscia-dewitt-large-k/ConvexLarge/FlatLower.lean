import ConvexLarge.Lift
import ConvexLarge.FlatWords
import ConvexGrowth.Replicate

/-! Explicit lower estimates in terms of the number of tables. -/
namespace ConvexLarge.Flat
open ConvexGrowth
open scoped Classical

variable {n k D K C : ℕ}

theorem finite_lower (hD : 0 < D) (hK : 0 < K) (hC : 0 < C) (hS : K ≤ 2*D+1)
    (hk : times D C*(K+3) ≤ k+2) (hn : 0 < n/times D C) :
    Fintype.card (Layer K C D) ^ (n/times D C-margin D) *
      (times D C).factorial^(n/times D C) ≤ LocalConvex.count k n := by
  obtain ⟨out,hi,ho⟩ := word_family hn hD hK hC hS
  exact (Nat.mul_le_mul_right _ (many_assignments hC hS _)).trans
    (lift_count (by unfold times; omega) hk out hi ho)

theorem lower_rate (hD : 0 < D) (hK : 0 < K) (hC : 0 < C) (hS : K ≤ 2*D+1)
    (hk : times D C*(K+3) ≤ k+2) (hk' : 3 ≤ k) :
    (Fintype.card (Layer K C D) : ℝ) * (times D C).factorial ≤ rate k ^ times D C := by
  suffices Repeatable k (times D C) (Fintype.card (Layer K C D) * (times D C).factorial) by
    simpa only [Nat.cast_mul] using this.bound hk'
  have hm : 0 < times D C := Nat.succ_pos _
  refine ⟨hm,times D C*margin D,fun b hb n hn => ?_⟩
  have hn' : margin D+2*b ≤ n/times D C := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rwa [Nat.mul_comm,Nat.mul_add]
  apply le_trans _ (finite_lower hD hK hC hS hk (by omega))
  rw [mul_pow]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (layer_pos hC hS) (by omega))
    (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega))

end ConvexLarge.Flat
