import SmallCoupling.Variational

/-! The two seams change only four odd cubic monomials. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


namespace Chain

open Cut

variable {m n k : ℕ} [NeZero m] [NeZero n] (L : Chain k V)

def seam (i j : ZMod k) := L.q i - L.x i * L.x j * L.h i

theorem seam_local {s : Finset (ZMod k)} {i j : ZMod k}
    (hi : i ∈ s) (h : i+1 ∈ s) (hj : j ∈ s) : L.Local s true (L.seam i j) :=
  .sub (.mul (.mul (.atom hi .x) (.atom h .x)) (.atom hi .edge))
    (.mul (.mul (.atom hi .x) (.atom hj .x)) (.atom hi .edge))

theorem seam_bound (i j : ZMod k) : ‖L.seam i j‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (L.norm_q _)
    (norm_prod (norm_prod (L.norm_x _) (L.norm_x _)) (L.norm_h _))).trans_eq (by norm_num))

theorem break_segment (h : n ≤ k) (p : ZMod k) :
    (∑ i, L.q (segment h p i)) - (L.block (segment h p)).Q₀ =
      L.seam (segment h p (-1)) (segment h p 0) := by
  let j := segment h p
  change (∑ i, L.q (j i)) - ∑ i, (L.block j).q i = _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (-1)]
  · change L.q (j (-1)) - L.x (j (-1)) * L.x (j (-1+1)) * L.h (j (-1)) = _
    rw [neg_add_cancel]
    rfl
  · intro i _ hi
    have d : j (i+1) = j i + 1 := advance _ _ _ hi
    change L.q (j i) - L.x (j i) * L.x (j (i+1)) * L.h (j i) = 0
    rw [d, q, sub_self]
  · simp

def ends (m n : ℕ) [NeZero m] [NeZero n] : Finset (ZMod (m+n)) :=
  {lhs m n (-1), lhs m n 0, rhs m n (-1), rhs m n 0}

theorem ends_card : (ends m n).card ≤ 4 := by
  unfold ends
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  simp

variable (P : Chain (m+n) V)

def pairedQ (g : ℝ) :=
  (P.block (lhs m n)).Q g + (P.block (rhs m n)).Q g

theorem paired_diff (g : ℝ) :
    P.Q g - P.pairedQ g =
      P.seam (lhs m n (-1)) (lhs m n 0) + P.seam (rhs m n (-1)) (rhs m n 0) := by
  have a : P.U = (P.block (lhs m n)).U + (P.block (rhs m n)).U := split_sum _
  have x : (∑ i, P.q (lhs m n i)) - (P.block (lhs m n)).Q₀ =
      P.seam (lhs m n (-1)) (lhs m n 0) := P.break_segment _ _
  have y : (∑ i, P.q (rhs m n i)) - (P.block (rhs m n)).Q₀ =
      P.seam (rhs m n (-1)) (rhs m n 0) := P.break_segment _ _
  rw [pairedQ, Q, Q, Q, a, smul_add, ← x, ← y, Q₀, split_sum P.q]
  abel

theorem paired_local (g : ℝ) : P.Local (ends m n) true (P.Q g - P.pairedQ g) := by
  rw [P.paired_diff]
  apply Local.add
  · exact P.seam_local (by simp [ends]) (by rw [lhs_last]; simp [ends]) (by simp [ends])
  exact P.seam_local (by simp [ends]) (by rw [rhs_last]; simp [ends]) (by simp [ends])

theorem paired_bound (g : ℝ) : ‖P.Q g - P.pairedQ g‖ ≤ 4 := by
  rw [P.paired_diff]
  exact (norm_add_le _ _).trans ((add_le_add (P.seam_bound _ _)
    (P.seam_bound _ _)).trans_eq (by norm_num))

end Chain
end SmallCoupling
