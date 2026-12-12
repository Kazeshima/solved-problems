import SmallCoupling.Seam

/-! A boundary correction independent of the lengths of both pieces. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


omit [CompleteSpace V] in
theorem norm_anti {a b : Op V} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖ac a b‖ ≤ 2*x*y := by
  have h := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have k := mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb)
  exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le a b).trans h)
    ((norm_mul_le b a).trans k)).trans_eq (by ring))

theorem change_H (a b : Op V) {x : ℝ}
    (h : ‖ac a (star (a-b))‖ ≤ x) (d : ‖a-b‖ ≤ 4) :
    ‖H a - H b‖ ≤ 2*x + 32 := by
  have e : H a - H b =
      ac a (star (a-b)) + star (ac a (star (a-b))) - ac (a-b) (star (a-b)) := by
    simp only [H, ac, star_sub, star_add, star_mul, star_star]
    noncomm_ring
  rw [e]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [star_norm, two_mul]
    exact add_le_add h h
  · exact (norm_anti d (show ‖star (a-b)‖ ≤ 4 by rwa [star_norm])).trans_eq (by norm_num)

def seamCost (g : ℝ) := 128 * (1 + |g|) + 32

theorem cost_nonneg (g : ℝ) : 0 ≤ seamCost g := by unfold seamCost; positivity

namespace Chain

variable {m n k : ℕ} [NeZero k] [NeZero m] [NeZero n] (L : Chain k V)

theorem touch {s : Finset (ZMod k)} (hs : s.card ≤ 4) {d : Op V}
    (hd : L.Local s true d) (bd : ‖d‖ ≤ 4) (g : ℝ) :
    ‖ac (L.Q g) (star d)‖ ≤ 64 * (1 + |g|) := by
  let f := fun i => L.q i + g • L.x i
  have q : L.Q g = ∑ i, f i := by
    simp only [f,Q,Q₀,U,Finset.sum_add_distrib,Finset.smul_sum]
  let a := fun i => ac (f i) (star d)
  let t := s ∪ s.image (· - 1)
  have ht : t.card ≤ 8 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans hs))
  have red : ∑ i ∈ t, a i = ∑ i, a i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have u : i ∉ s := fun h => hi (Finset.mem_union.mpr (.inl h))
    have v : i+1 ∉ s := fun h => hi (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)))
    have c : L.Local {i,i+1} true (f i) :=
      .add (.mul (.mul (.atom (by simp) .x) (.atom (by simp) .x)) (.atom (by simp) .edge))
        (.smul _ (.atom (by simp) .x))
    exact swap_odd.mp (c.swap hd.adj (by simp [u,v]))
  rw [q, ac_sum_left]
  change ‖∑ i, a i‖ ≤ _
  rw [← red]
  have y : ‖star d‖ ≤ 4 := by rwa [star_norm]
  have b (i : ZMod k) : ‖f i‖ ≤ 1 + |g| := by
    apply (norm_add_le _ _).trans
    apply add_le_add (L.norm_q _)
    rw [norm_smul g (L.x i), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (L.norm_x _)
  exact (norm_sum_card t a (by positivity) ht (fun i => norm_anti (b i) y)).trans_eq
    (by push_cast; ring)

variable (P : Chain (m+n) V)

theorem seam_estimate (g : ℝ) : ‖H (P.Q g) - H (P.pairedQ g)‖ ≤ seamCost g :=
  (change_H _ _ (P.touch ends_card (P.paired_local g) (P.paired_bound g) g)
    (P.paired_bound g)).trans_eq (by unfold seamCost; ring)

theorem quasiadd {g e f a : ℝ}
    (h : Ground (P.Q g) a) (x : Ground ((P.block (Cut.lhs m n)).Q g) e)
    (y : Ground ((P.block (Cut.rhs m n)).Q g) f) :
    |a - (e+f)| ≤ seamCost g :=
  (h.dist (P.joint_ground split_sites x y)).trans (P.seam_estimate g)

end Chain
end SmallCoupling
