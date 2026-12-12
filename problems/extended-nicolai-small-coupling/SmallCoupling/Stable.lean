import SmallCoupling.Singular

/-! Continuity of each ordered singular value under operator-norm perturbations. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap Filter Topology

omit [CompleteSpace V]

variable [FiniteDimensional ℂ V] {k : ℕ}

omit [FiniteDimensional ℂ V] in
theorem gap_le (a b : Op V) (x : V) :
    ‖a x‖ ≤ ‖a-b‖ * ‖x‖ + ‖b x‖ := by
  have t := (norm_sub_le (a x-b x) (-(b x)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at t
  exact t.trans (add_le_add_right ((a-b).le_opNorm x) _)

theorem low_diff (p : 0 < k) (d : k ≤ finrank ℂ V) (a b : Op V) :
    low a k - low b k ≤ ‖a-b‖ := by
  rw [sub_le_comm]
  apply le_csInf (many_nonempty b d)
  rintro r ⟨W,t,f⟩
  rw [sub_le_iff_le_add,add_comm]
  apply Many.bound _ p
  refine ⟨W,t,fun x hx => ?_⟩
  rw [add_mul]
  exact (gap_le a b x).trans (add_le_add_left (f _ hx) _)

theorem high_diff (p : 0 < k) (d : k ≤ finrank ℂ V) (a b : Op V) :
    high a k - high b k ≤ ‖a-b‖ := by
  rw [sub_le_iff_le_add]
  apply csSup_le (expands_nonempty a d)
  rintro r ⟨W,t,f⟩
  rw [← sub_le_iff_le_add']
  apply Expands.bound _ p
  refine ⟨W,t,fun x hx => ?_⟩
  rw [sub_mul,sub_le_iff_le_add']
  exact (f x hx).trans (gap_le a b x)

theorem low_continuous (p : 0 < k) (d : k ≤ finrank ℂ V) :
    Continuous (fun a : Op V => low a k) := by
  apply Metric.continuous_iff.mpr
  intro a ε h
  refine ⟨ε,h,fun b hb => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hb
  exact abs_lt.mpr ⟨by linarith [low_diff p d a b,norm_sub_rev a b],
    (low_diff p d b a).trans_lt hb⟩

theorem high_continuous (p : 0 < k) (d : k ≤ finrank ℂ V) :
    Continuous (fun a : Op V => high a k) := by
  apply Metric.continuous_iff.mpr
  intro a ε h
  refine ⟨ε,h,fun b hb => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hb
  exact abs_lt.mpr ⟨by linarith [high_diff p d a b,norm_sub_rev a b],
    (high_diff p d b a).trans_lt hb⟩

end SmallCoupling
