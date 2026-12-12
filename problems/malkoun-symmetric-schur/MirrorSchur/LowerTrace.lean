import MirrorSchur.Segments

/-! The other extremum at order one. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
open TraceSchur (tr tr_add tr_sub tr_weighted)

variable {A B D : Mat (Fin n)}

def gap (A B D : Mat (Fin n)) :=
  tr (A * (B-D)^2) + 3*tr (A*B^2) + 3*tr (A*D^2)

theorem gap_eq (a : A.IsHermitian) (b : B.IsHermitian) (d : D.IsHermitian) :
    7*e (R A B D) 1 - 5*e (L A B D) 1 = 10*(gap A B D + gap B D A + gap D A B) := by
  rw [e_trace, e_trace, L, R, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_ofNat (n := 5), ← Complex.ofReal_ofNat (n := 6), tr_scale, tr_scale,
    tr_add, tr_add, tr_scale]
  simp only [S, T, U, gap, pow_succ _ 2, sq, add_mul, mul_add, mul_sub, sub_mul, tr_add,
    tr_sub, mul_assoc]
  simp only [rotate_tr, reverse_tr a b d, reverse_tr b d a, reverse_tr d a b]
  rw [reverse_tr a b a, reverse_tr a d a, reverse_tr b d b]
  ring

theorem gterm (a : A.PosSemidef) (b : B.IsHermitian) : 0 ≤ tr (A*B^2) := by
  simpa only [b.eq, sq] using tr_weighted a B

theorem gap_nonneg (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    0 ≤ gap A B D := by
  unfold gap
  linarith [gterm a (b.1.sub d.1), gterm a b.1, gterm a d.1]

theorem lower_trace (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    (5/7) * e (L A B D) 1 ≤ e (R A B D) 1 := by
  linarith [gap_eq a.1 b.1 d.1, gap_nonneg a b d, gap_nonneg b d a, gap_nonneg d a b]

theorem lower_trace_strict (hn : 1 ≤ n) (a : A.PosDef) (b : B.PosDef) (d : D.PosDef) :
    (5/7) * e (L A B D) 1 < e (R A B D) 1 := by
  have ht := e_pos (a.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit b.isUnit)) hn
  rw [b.1.eq, e_trace, TraceSchur.tr_rot, ← mul_assoc, ← sq, TraceSchur.tr_rot] at ht
  have g : 0 < gap A B D := by
    unfold gap
    linarith [gterm a.posSemidef (b.1.sub d.1), gterm a.posSemidef d.1]
  linarith [gap_eq a.1 b.1 d.1,
    gap_nonneg b.posSemidef d.posSemidef a.posSemidef,
    gap_nonneg d.posSemidef a.posSemidef b.posSemidef]

end
end MirrorSchur
