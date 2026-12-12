import SmallCoupling.Contraction

/-! Joint occupation spaces on the vacuum of all even-site hole modes. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

omit [CompleteSpace V] in
theorem ac_apply {a b : Op V} (h : ac a b = 0) (v : V) :
    a (b v) = -b (a v) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [ac, add_apply, mul_apply, zero_apply] using DFunLike.congr_fun h v

omit [CompleteSpace V] in
theorem nil_apply {a : Op V} (h : ac a a = 0) (v : V) : a (a v) = 0 := by
  have b := ac_apply h v
  have e : (2:ℂ) • a (a v) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp b
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem ac_one {a : Op V} (h : ac a (star a) = 1) (v : V) :
    a (star a v) + star a (a v) = v := by
  simpa only [ac, add_apply, mul_apply, one_apply] using DFunLike.congr_fun h v

namespace Chain

variable {n : ℕ} (L : Chain n V)

/-- A subset records occupied odd-site holes. All even-site holes are absent. -/
def cell (S : Finset (ZMod n)) : Submodule ℂ V where
  carrier := {v | (∀ i, L.h i v = 0) ∧ ∀ i, L.hole i v = if i ∈ S then v else 0}
  add_mem' := by
    rintro u v ⟨hu,du⟩ ⟨hv,dv⟩
    exact ⟨fun i => by rw [map_add, hu, hv, add_zero], fun i => by
      rw [map_add, du, dv]
      split <;> simp⟩
  smul_mem' := by
    rintro r v ⟨h,d⟩
    exact ⟨fun i => by rw [map_smul, h, smul_zero], fun i => by
      rw [map_smul, d]
      split <;> simp⟩
  zero_mem' := ⟨fun _ => map_zero _, fun _ => by simp⟩

theorem hole_cross {i j : ZMod n} (h : i ≠ j) (v : V) :
    L.hole i (L.x j v) = L.x j (L.hole i v) := by
  have d : ac (star (L.x i)) (L.x j) = 0 := by rw [ac_symm, L.xd, if_neg h.symm]
  rw [hole, mul_apply, ac_apply d, map_neg, ac_apply (L.xx i j), neg_neg, mul_apply]

theorem hole_cross_adj {i j : ZMod n} (h : i ≠ j) (v : V) :
    L.hole i (star (L.x j) v) = star (L.x j) (L.hole i v) := by
  have d : ac (L.x i) (star (L.x j)) = 0 := by rw [L.xd, if_neg h]
  rw [hole, mul_apply, ac_apply (ac_star_zero (L.xx i j)), map_neg,
    ac_apply d, neg_neg, mul_apply]

theorem xdx (i : ZMod n) (v : V) : L.hole i (L.x i v) = L.x i v := by
  simpa only [hole, mul_apply, nil_apply (L.xx i i), map_zero, add_zero]
    using ac_one (L.xac i) (L.x i v)

theorem dxd (i : ZMod n) (v : V) : star (L.x i) (L.hole i v) = star (L.x i) v := by
  simpa only [hole, mul_apply, nil_apply (ac_star_zero (L.xx i i)), map_zero, zero_add]
    using ac_one (L.xac i) (star (L.x i) v)

variable {v : V} {S : Finset (ZMod n)} {i : ZMod n}

theorem cell_full (hv : v ∈ L.cell S) (hi : i ∈ S) : L.x i v = 0 := by
  have h := hv.2 i
  rw [if_pos hi, hole, mul_apply] at h
  exact (congrArg (L.x i) h.symm).trans (nil_apply (L.xx i i) _)

theorem cell_empty (hv : v ∈ L.cell S) (hi : i ∉ S) : star (L.x i) v = 0 := by
  rw [← L.dxd i, hv.2 i, if_neg hi, map_zero]

theorem insert_cell (h : v ∈ L.cell S) (i : ZMod n) : L.x i v ∈ L.cell (insert i S) := by
  constructor
  · intro j
    rw [ac_apply (L.hx j i), h.1, map_zero, neg_zero]
  · intro j
    by_cases w : j = i
    · subst j
      rw [L.xdx, if_pos (Finset.mem_insert_self _ _)]
    rw [L.hole_cross w, h.2]
    simp only [Finset.mem_insert, w, false_or]
    split <;> simp

theorem erase_cell (h : v ∈ L.cell S) (i : ZMod n) :
    star (L.x i) v ∈ L.cell (S.erase i) := by
  constructor
  · intro j
    rw [ac_apply (L.hxd j i), h.1, map_zero, neg_zero]
  · intro j
    by_cases w : j = i
    · subst j
      rw [if_neg (show i ∉ S.erase i by simp), hole, mul_apply,
        nil_apply (ac_star_zero (L.xx i i)), map_zero]
    rw [L.hole_cross_adj w, h.2]
    simp only [Finset.mem_erase, Ne, w, not_false_eq_true, true_and]
    split <;> simp

end Chain
end SmallCoupling
