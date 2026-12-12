import SmallCoupling.Block

/-! Variational estimates for the finite-chain ground level. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open ContinuousLinearMap
open scoped InnerProductSpace

theorem Ground.compare {a b : Op V} {e f : ℝ} (h : Ground a e) (j : Ground b f) :
    e - f ≤ ‖H a - H b‖ := by
  obtain ⟨v,hv,d⟩ := j.1
  apply (sub_le_sub (h.2 _ hv) d.le).trans
  rw [← ac_energy, ← ac_energy, ← H, ← H, ← Complex.sub_re, ← inner_sub_right, ← sub_apply]
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  rw [hv, one_mul]
  simpa only [hv, mul_one] using (H a - H b).le_opNorm v

theorem Ground.dist {a b : Op V} {e f : ℝ} (h : Ground a e) (j : Ground b f) :
    |e - f| ≤ ‖H a - H b‖ := by
  rw [abs_le]
  exact ⟨by linarith [j.compare h,norm_sub_rev (H b) (H a)],h.compare j⟩

namespace Chain

variable {m n k : ℕ} [NeZero m] [NeZero n] (L : Chain k V)

theorem joint_energy {j : ZMod m ↪ ZMod k} {l : ZMod n ↪ ZMod k}
    (d : Disjoint (sites j) (sites l)) (g : ℝ) (v : V) :
    energy ((L.block j).Q g + (L.block l).Q g) v =
      energy ((L.block j).Q g) v + energy ((L.block l).Q g) v := by
  rw [← ac_energy, ← H, L.sum_H d g, add_apply, inner_add_right, Complex.add_re,
    H, H, ac_energy, ac_energy]

theorem joint_ground {j : ZMod m ↪ ZMod k} {l : ZMod n ↪ ZMod k}
    (d : Disjoint (sites j) (sites l)) {g e f : ℝ}
    (h : Ground ((L.block j).Q g) e) (b : Ground ((L.block l).Q g) f) :
    Ground ((L.block j).Q g + (L.block l).Q g) (e+f) := by
  obtain ⟨w,z,a,c⟩ := L.simultaneous d h b
  let v := (‖w‖:ℂ)⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) z
  have p : H ((L.block j).Q g) v = (e:ℂ) • v := by
    unfold v
    rw [map_smul,a,smul_comm]
  have q : H ((L.block l).Q g) v = (f:ℂ) • v := by
    unfold v
    rw [map_smul,c,smul_comm]
  constructor
  · exact ⟨v,hv,by rw [L.joint_energy d,energy_of_eigen p,energy_of_eigen q,hv,one_pow,
      mul_one,mul_one]⟩
  intro u hu
  rw [L.joint_energy d]
  exact add_le_add (h.2 u hu) (b.2 u hu)

theorem quadratic [FiniteDimensional ℂ V] [Nontrivial V] [NeZero k]
    {g e : ℝ} (h : Ground (L.Q g) e) : e ≤ k * g^2 := by
  obtain ⟨m,w,hw,d,_,_⟩ := L.seed
  obtain ⟨a,b⟩ := L.parity_Q₀ d
  have t : energy L.U w = k := by
    rw [← ac_energy,L.Uac,smul_apply,one_apply,← Complex.coe_smul,inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K,hw]
  apply (h.2 w hw).trans_eq
  rw [energy,Q,star_add,star_smul,star_trivial g,add_apply,a,zero_add,add_apply,b,zero_add,
    smul_apply,smul_apply,norm_smul,norm_smul,mul_pow,mul_pow,← mul_add,← energy,t,
    Real.norm_eq_abs,sq_abs,mul_comm]

end Chain
end SmallCoupling
