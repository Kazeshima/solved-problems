import MirrorSchur.Homogeneous
import MirrorSchur.Pad

/-! The ratio set for strictly positive definite matrices with integer entries. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def values (n k : ℕ) : Set ℝ :=
  {x | ∃ A B D : Mat (Fin n), A.PosDef ∧ B.PosDef ∧ D.PosDef ∧
    integral A ∧ integral B ∧ integral D ∧ 0 < e (L A B D) k ∧
    x = e (R A B D) k / e (L A B D) k}

theorem scaled_value {a b d : Mat (Fin n)} (ha : a.PosDef ∧ integral a)
    (hb : b.PosDef ∧ integral b) (hd : d.PosDef ∧ integral d)
    {k : ℕ} {u : ℝ} (hu : 0 < u)
    (hp : 0 < e (L ((u:ℂ) • a) ((u:ℂ) • b) ((u:ℂ) • d)) k) :
    e (R ((u:ℂ) • a) ((u:ℂ) • b) ((u:ℂ) • d)) k /
    e (L ((u:ℂ) • a) ((u:ℂ) • b) ((u:ℂ) • d)) k ∈ values n k := by
  rw [l_scale, ← Complex.ofReal_pow, e_smul] at hp
  have h : 0 < (u^3)^k := by positivity
  refine ⟨a,b,d,ha.1,hb.1,hd.1,ha.2,hb.2,hd.2,pos_of_mul_pos_right hp h.le, ?_⟩
  rw [r_scale, l_scale, ← Complex.ofReal_pow, e_smul, e_smul, mul_div_mul_left _ _ h.ne']

theorem real_mem_closure {a b d : Mat (Fin n)}
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hd : d.PosSemidef)
    (ra : isReal a) (rb : isReal b) (rd : isReal d)
    {k : ℕ} (h : 0 < e (L a b d) k) :
    e (R a b d) k / e (L a b d) k ∈ closure (values n k) := by
  obtain ⟨x,hx,ax⟩ := approximation ha ra
  obtain ⟨y,hy,ay⟩ := approximation hb rb
  obtain ⟨z,hz,az⟩ := approximation hd rd
  have hl := l_limit k ax ay az
  apply mem_closure_of_tendsto ((r_limit k ax ay az).div hl h.ne')
  filter_upwards [eventually_gt_atTop 0, hl.eventually (lt_mem_nhds h)] with j hj hp
  simp only [Pi.div_apply, scaled, step, ← Complex.ofReal_pow] at hp ⊢
  exact scaled_value (hx j) (hy j) (hz j) (by positivity) hp

theorem pad_closure {a b d : Mat (Fin m)} (h : valid a b d) (r : ℕ) :
    ratio a b d ∈ closure (values (m+r) m) := by
  obtain ⟨hp,hq⟩ := pad (A := a) (B := b) (D := d) r
  let z : Mat (Fin r) := 0
  have hz : z.PosSemidef := PosSemidef.zero
  rw [ratio, ← hp, ← hq]
  exact real_mem_closure (join_psd h.1 hz) (join_psd h.2.1 hz) (join_psd h.2.2.1 hz)
    (real_join h.2.2.2.2.1 real_zero) (real_join h.2.2.2.2.2.1 real_zero)
    (real_join h.2.2.2.2.2.2 real_zero) (hp.symm ▸ h.2.2.2.1)

theorem approaches.mem_closure {x : ℝ} (h : approaches m x) (hm : m ≤ n) :
    x ∈ closure (values n m) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨a,b,d,h,f⟩ := h
  exact isClosed_closure.mem_of_tendsto f (h.mono fun _ ht => pad_closure ht r)

end
end MirrorSchur
