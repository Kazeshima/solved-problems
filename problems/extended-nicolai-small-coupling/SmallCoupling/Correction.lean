import SmallCoupling.Generator

/-! The first-order lifting identity on an arbitrary independent occupation string. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap Submodule

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

variable {s : Finset (ZMod n)} {w : V}

omit [NeZero n] in
theorem weighted_cell (h : w ∈ L.cell s) (i : ZMod n) :
    L.weight i (L.x i w) ∈ L.cell (insert i s) := by
  have a := L.insert_cell h i
  rw [L.weight_cell a i]
  split
  · rw [← Complex.coe_smul]
    exact Submodule.smul_mem _ _ a
  exact a

theorem lift_eq (h : w ∈ L.cell s) (good : Cycle.indep s)
    (h1 : (1 : ZMod n) ≠ 0) (i : ZMod n) :
    L.liftAt i w = star L.Q₀ (L.weight i (L.x i w)) := by
  let v := L.weight i (L.x i w)
  have f : ∑ j ∈ ({i,i-1} : Finset (ZMod n)), star (L.q j) v =
      ∑ j, star (L.q j) v := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have d : j ≠ i := fun e => hj (by simp [e])
    have b : j+1 ≠ i := fun e => hj
      (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (eq_sub_iff_add_eq.mpr e))))
    apply L.adj_empty (L.weighted_cell h i)
    simp only [Finset.mem_insert, d, b, false_or]
    by_cases c : j ∈ s
    · exact .inr (good j c)
    exact .inl c
  have ne : i ≠ i-1 := fun e => h1
    (add_left_cancel ((eq_sub_iff_add_eq.mp e).trans (add_zero _).symm))
  rw [Finset.sum_insert (by simpa using ne : i ∉ ({i-1} : Finset (ZMod n))),
    Finset.sum_singleton] at f
  rw [liftAt, mul_apply, mul_apply, add_apply, Q₀, star_sum, sum_apply]
  exact f

theorem lift_parity (h : w ∈ L.cell s) (good : Cycle.indep s)
    (h1 : (1 : ZMod n) ≠ 0) (i : ZMod n) :
    L.x i w - L.Q₀ (L.liftAt i w) ∈ L.parity (-Cycle.phase s) := by
  by_cases a : i ∈ s
  · rw [liftAt, mul_apply, L.cell_full h a]
    simp
  have ne : i-1 ≠ i := fun e => h1
    (add_left_cancel ((eq_sub_iff_add_eq.mp e.symm).trans (add_zero _).symm))
  have ne' : i+1 ≠ i := fun e => h1 (add_left_cancel (e.trans (add_zero _).symm))
  have d := L.weighted_cell h i
  rw [liftAt, mul_apply, mul_apply, add_apply, map_add, L.Q₀_adj_q d h1 i,
    L.Q₀_adj_q d h1 (i-1), L.weight_cell (L.insert_cell h i)]
  simp only [Finset.mem_insert, ne, ne', sub_add_cancel, false_or, true_or,
    true_and, and_true]
  by_cases b : i-1 ∈ s
  · by_cases c : i+1 ∈ s
    · simp only [b, c, if_true, and_self]
      have r : L.x i w - ((1/2:ℝ) • L.x i w + (1/2:ℝ) • L.x i w) = 0 := by module
      rw [r]
      exact zero_mem _
    simp [b,c]
  by_cases c : i+1 ∈ s
  · simp [b,c]
  have ok : Cycle.indep (insert i s) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · simpa only [Finset.mem_insert, ne', false_or] using c
    simp only [Finset.mem_insert]
    exact fun e => e.elim (fun t => b ((eq_sub_iff_add_eq.mpr t) ▸ hs)) (good j hs)
  simp only [b,c,if_false, false_and, add_zero, sub_zero]
  exact L.included ok (Cycle.add_phase a) (L.insert_cell h i)

theorem generator_parity {m : ℤ} (h : w ∈ L.parity m) (h1 : (1 : ZMod n) ≠ 0) :
    (L.U + L.Q₀ * L.generator) w ∈ L.parity (-m) := by
  let f := (L.U + L.Q₀ * L.generator).toLinearMap
  apply (show L.parity m ≤ (L.parity (-m)).comap f from ?_) h
  refine L.over_parity fun s good e v hv => ?_
  change (L.U + L.Q₀ * L.generator) v ∈ L.parity (-m)
  rw [add_apply, mul_apply, L.generator_cell hv, map_neg, map_sum, U, sum_apply,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← e]
  exact Submodule.sum_mem _ fun i _ => L.lift_parity hv good h1 i

theorem adj_generator {m : ℤ} (h : w ∈ L.parity m) (h1 : (1 : ZMod n) ≠ 0) :
    star L.Q₀ (L.generator w) = 0 := by
  let f := (star L.Q₀ * L.generator).toLinearMap
  apply (show L.parity m ≤ LinearMap.ker f from ?_) h
  refine L.over_parity fun s good _ v hv => ?_
  change star L.Q₀ (L.generator v) = 0
  rw [L.generator_cell hv, map_neg, map_sum]
  simp only [L.lift_eq hv good h1, L.Q₀_nil, Finset.sum_const_zero, neg_zero]

end Chain
end SmallCoupling
