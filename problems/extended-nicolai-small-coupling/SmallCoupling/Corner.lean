import SmallCoupling.Seed

/-! On the even-site hole vacuum, the cubic Hamiltonian counts occupied bonds. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap Submodule

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

variable {s : Finset (ZMod n)} {w : V}

theorem cell_Q₀ (h : w ∈ L.cell s) : L.Q₀ w = 0 := by
  rw [Q₀, sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [q, mul_apply, h.1 i, map_zero]

omit [NeZero n] in
theorem adj_q (i : ZMod n) (w : V) :
    star (L.q i) w = star (L.h i) (star (L.x (i+1)) (star (L.x i) w)) := by
  rw [q, star_mul, star_mul, mul_apply, mul_apply]

omit [NeZero n] in
theorem adj_empty (h : w ∈ L.cell s) (i : ZMod n)
    (hbad : i ∉ s ∨ i+1 ∉ s) : star (L.q i) w = 0 := by
  rw [L.adj_q]
  rcases hbad with a|a
  · rw [L.cell_empty h a, map_zero, map_zero]
  have z : i+1 ∉ s.erase i := fun e => a (Finset.mem_of_mem_erase e)
  rw [L.cell_empty (L.erase_cell h i) z, map_zero]

theorem cell_adjoint (h : w ∈ L.cell s) (good : Cycle.indep s) :
    star L.Q₀ w = 0 := by
  rw [Q₀, star_sum, sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact L.adj_empty h i (by by_cases hi : i ∈ s; exact .inr (good i hi); exact .inl hi)

theorem parity_Q₀ {m : ℤ} (h : w ∈ L.parity m) : L.Q₀ w = 0 ∧ star L.Q₀ w = 0 := by
  apply (show L.parity m ≤ LinearMap.ker L.Q₀.toLinearMap ⊓
    LinearMap.ker (star L.Q₀).toLinearMap from ?_) h
  exact L.over_parity fun _ good _ _ hx => ⟨L.cell_Q₀ hx, L.cell_adjoint hx good⟩

omit [NeZero n] in
theorem q_adj (h : w ∈ L.cell s) (h1 : (1 : ZMod n) ≠ 0) (i j : ZMod n) :
    L.q j (star (L.q i) w) =
      if j = i then L.hole i (L.hole (i+1) w) else 0 := by
  let v := star (L.x (i+1)) (star (L.x i) w)
  have f : L.h j v = 0 := (L.erase_cell (L.erase_cell h i) (i+1)).1 j
  have e := DFunLike.congr_fun (L.hd j i) v
  rw [ac, add_apply, mul_apply, mul_apply, f, map_zero, add_zero] at e
  rw [L.adj_q, q, mul_apply]
  change (L.x j * L.x (j+1)) (L.h j (star (L.h i) v)) = _
  rw [e]
  split
  next b =>
    subst j
    have d : i+1 ≠ i := fun k => h1 (add_left_cancel (k.trans (add_zero _).symm))
    rw [one_apply, mul_apply]
    change L.x i (L.hole (i+1) (star (L.x i) w)) = _
    rw [L.hole_cross_adj d, hole, mul_apply]
    rfl
  rw [zero_apply, map_zero]

theorem Q₀_adj_q (h : w ∈ L.cell s) (h1 : (1 : ZMod n) ≠ 0) (i : ZMod n) :
    L.Q₀ (star (L.q i) w) = if i ∈ s ∧ i+1 ∈ s then w else 0 := by
  rw [Q₀, sum_apply]
  simp only [L.q_adj h h1]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), h.2]
  by_cases a : i+1 ∈ s
  · simp [a,h.2]
  simp [a]

end Chain
end SmallCoupling
