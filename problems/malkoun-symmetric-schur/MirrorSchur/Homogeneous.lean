import MirrorSchur.Density

/-! Scaling of the polynomials and continuity of the principal-minor sums. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
variable (A B D : Mat (Fin n)) (x : ℂ)

theorem l_scale : L (x • A) (x • B) (x • D) = (x^3) • L A B D := by
  rw [L, L, S, S, U, U, ← smul_add, ← smul_add]
  simp only [smul_pow]
  simp only [smul_add, smul_smul, mul_left_comm, mul_comm, mul_assoc]

theorem r_scale : R (x • A) (x • B) (x • D) = (x^3) • R A B D := by
  rw [R, R, S, S, T, T, ← smul_add, ← smul_add]
  simp only [smul_pow, ← smul_add]
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  simp only [smul_add, smul_smul, pow_succ, pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc]

theorem e_continuous (k : ℕ) : Continuous (fun X : Mat (Fin n) => e X k) := by
  simp_rw [e_eq]
  refine continuous_finset_sum _ (fun s _ => ?_)
  exact Complex.continuous_re.comp
    (continuous_id.matrix_submatrix (Subtype.val : s → Fin n) Subtype.val).matrix_det

variable {A B D}
variable {a b d : ℕ → Mat (Fin n)}

theorem l_limit (k : ℕ) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun j => e (L (a j) (b j) (d j)) k) atTop (𝓝 (e (L A B D) k)) := by
  have hs := ((ha.add hb).add hd).pow 3
  have hu := ((ha.pow 3).add (hb.pow 3)).add (hd.pow 3)
  have h := (tendsto_const_nhds (x := (2:ℂ))).smul
    (hs.add ((tendsto_const_nhds (x := (6:ℂ))).smul hu))
  exact ((e_continuous k).tendsto _).comp h

theorem r_limit (k : ℕ) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun j => e (R (a j) (b j) (d j)) k) atTop (𝓝 (e (R A B D) k)) := by
  have hs := (ha.add hb).add hd
  have ht := ((ha.pow 2).add (hb.pow 2)).add (hd.pow 2)
  have h := (tendsto_const_nhds (x := (5:ℂ))).smul ((hs.mul ht).add (ht.mul hs))
  exact ((e_continuous k).tendsto _).comp h

end
end MirrorSchur
