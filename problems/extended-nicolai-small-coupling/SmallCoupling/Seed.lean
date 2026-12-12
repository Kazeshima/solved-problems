import SmallCoupling.Parity

/-! A normalized vector on the independent sets with no first-order obstruction. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap Submodule Module
open scoped InnerProductSpace

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

theorem U_nil (v : V) : L.U (L.U v) = 0 := by
  apply nil_apply
  simp [U, ac_sum_left, ac_sum_right, L.xx]

omit [NeZero n] in
theorem xq (i j : ZMod n) : ac (L.x i) (L.q j) = 0 := by
  rw [ac_symm]
  simp [q, ac_triple, L.hx, L.xx]

omit [NeZero n] in
theorem qq (i j : ZMod n) : ac (L.q i) (L.q j) = 0 := by
  rw [q, ac_triple]
  rw [ac_symm (L.h i), L.qh, L.xq, L.xq]
  simp

theorem Q₀_nil (v : V) : star L.Q₀ (star L.Q₀ v) = 0 := by
  apply nil_apply
  apply ac_star_zero
  simp [Q₀, ac_sum_left, ac_sum_right, L.qq]

theorem erase_parity {m : ℤ} {v : V} (hv : v ∈ L.parity m) (i : ZMod n) :
    star (L.x i) v ∈ L.parity (-m) := by
  apply (show L.parity m ≤ (L.parity (-m)).comap (star (L.x i)).toLinearMap from ?_) hv
  refine L.over_parity fun s hs h w hw => ?_
  change star (L.x i) w ∈ L.parity (-m)
  by_cases a : i ∈ s
  · have j : Cycle.indep (s.erase i) :=
      fun z hz k => hs z (Finset.mem_of_mem_erase hz) (Finset.mem_of_mem_erase k)
    exact L.included j (by rw [Cycle.erase_phase a, h]) (L.erase_cell hw i)
  rw [L.cell_empty hw a]
  exact Submodule.zero_mem _

theorem adj_parity {m : ℤ} {v : V} (hv : v ∈ L.parity m) :
    star L.U v ∈ L.parity (-m) := by
  rw [U, star_sum, sum_apply]
  exact Submodule.sum_mem _ fun i _ => L.erase_parity hv i

variable [FiniteDimensional ℂ V]

theorem compressed_kernel {m : ℤ} (h : finrank ℂ (L.parity (-m)) < finrank ℂ (L.parity m)) :
    ∃ v, ‖v‖ = 1 ∧ v ∈ L.parity m ∧ (L.U + star L.U) v ∈ (L.parity (-m))ᗮ := by
  let A := L.parity m
  let B := L.parity (-m)
  let f : A →ₗ[ℂ] B := B.orthogonalProjection.toLinearMap.comp
    ((L.U + star L.U).toLinearMap.comp A.subtype)
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) h)
  let w := (‖v‖ : ℂ)⁻¹ • v
  have hw : f w = 0 := by
    unfold w
    rw [map_smul, LinearMap.mem_ker.mp hv, smul_zero]
  have nw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hn
  exact ⟨w, nw, w.property,
    Submodule.orthogonalProjection_eq_zero_iff.mp hw⟩

theorem seed [Nontrivial V] : ∃ (m : ℤ) (v : V), ‖v‖ = 1 ∧ v ∈ L.parity m ∧
    star L.U v = 0 ∧ L.U v ∈ (L.parity (-m))ᗮ := by
  obtain ⟨m,h⟩ := L.more
  obtain ⟨v,hu,hv,hw⟩ := L.compressed_kernel h
  have e := (Submodule.mem_orthogonal _ _).mp hw (star L.U v) (L.adj_parity hv)
  have z : ⟪star L.U v, L.U v⟫_ℂ = 0 := by
    rw [star_eq_adjoint, adjoint_inner_left, L.U_nil, inner_zero_right]
  rw [add_apply, inner_add_right, z, zero_add] at e
  have p := inner_self_eq_zero.mp e
  rw [add_apply, p, add_zero] at hw
  exact ⟨m,v,hu,hv,p,hw⟩

end Chain
end SmallCoupling
