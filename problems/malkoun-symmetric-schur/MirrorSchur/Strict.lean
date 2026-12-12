import MirrorSchur.Kernel

/-! No endpoint of the cubic comparison can be attained with a nonzero denominator. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B D : Mat ι}

theorem upper_kernels (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef) :
    kernels ((K:ℂ) • L A B D + R A B D) ((K:ℂ) • L A B D - R A B D) := by
  intro v hv
  let s := S A B D
  let r := Real.sqrt 6
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have g : (K:ℂ)*2*(r:ℂ) = 5 := by
    have h : K*2*r = 5 := by unfold K r; field_simp; ring
    exact_mod_cast h
  have eq : ((K:ℂ) * 2) • (sqterm s A r + sqterm s B r + sqterm s D r) =
      (K:ℂ) • L A B D + R A B D := by
    rw [sum_form a.1 b.1 d.1 r s rfl, ← Complex.ofReal_pow,
      show r^2 = 6 from Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat, add_right_comm,
      smul_add, smul_smul _ (r:ℂ), g, L, R, smul_smul]
  rw [← eq, smul_mulVec_assoc, smul_eq_zero] at hv
  have hk : (K:ℂ)*2 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr K_pos.ne') (by norm_num)
  obtain ⟨ha,hb,hd⟩ := aug_zero a b d hr s rfl (hv.resolve_left hk)
  simp only [L, R, S, T, U, pow_succ _ 2, sq, sub_mulVec, add_mulVec, smul_mulVec_assoc,
    ← mulVec_mulVec, ha, hb, hd, add_zero, mulVec_zero, smul_zero, sub_zero]

theorem trace_pos (a : A.PosSemidef) {k : ℕ} (hk : 0 < k) (h : 0 < e A k) : 0 < e A 1 := by
  rw [spectrum a.1, esymm] at h
  obtain ⟨s,hs,hn⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨j,hj⟩ := card_pos.mp ((mem_powersetCard.mp hs).2.symm ▸ hk : 0 < s.card)
  rw [spectrum a.1, esymm, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, prod_singleton]
  refine sum_pos' (fun i _ => a.eigenvalues_nonneg i) ⟨j,mem_univ _,?_⟩
  exact (a.eigenvalues_nonneg j).lt_of_ne fun e => hn (prod_eq_zero hj e.symm)

theorem strict (a : A.PosSemidef) (b : B.PosSemidef) (d : D.PosSemidef)
    {k : ℕ} (hk : 0 < k) (h : 0 < e (L A B D) k) :
    |e (R A B D) k| < K^k * e (L A B D) k := by
  let P := (K:ℂ) • L A B D + R A B D
  let Q := (K:ℂ) • L A B D - R A B D
  have hq : 0 < e Q 1 := by
    have ht := trace_pos (l_psd a b d) hk h
    have ht' := order_one a b d
    have hK : 1 < K := by nlinarith [K_sq, K_pos]
    rw [e_trace] at ht
    rw [e_trace, e_trace] at ht'
    unfold Q
    rw [e_trace, TraceSchur.tr_sub, tr_scale]
    nlinarith
  have e1 : P + Q = (2:ℂ) • ((K:ℂ) • L A B D) := by unfold P Q; rw [two_smul]; abel
  have e2 : P - Q = (2:ℂ) • R A B D := by unfold P Q; rw [two_smul]; abel
  have hpos : 0 < e (P+Q) k := by
    rw [e1, ← Complex.ofReal_ofNat (n := 2), e_smul, e_smul]
    exact mul_pos (by positivity) (mul_pos (pow_pos K_pos _) h)
  have f : |e (P-Q) k| < e (P+Q) k :=
    strict_compare (upper a b d) (lower a b d) (upper_kernels a b d) hq hk hpos
  rw [e1, e2, ← Complex.ofReal_ofNat (n := 2), e_smul, e_smul, e_smul, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^k by positivity)] at f
  exact lt_of_mul_lt_mul_left f (by positivity)

end
end MirrorSchur
