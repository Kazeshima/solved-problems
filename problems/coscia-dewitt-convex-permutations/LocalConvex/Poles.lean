import LocalConvex.Oscillation
import LocalConvex.Locality

/-! Infinitely many points where the denominator vanishes while the
numerator is strictly positive. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {k : ℕ} {q r s : ℝ}

theorem close_to_one (hr : r < 1) (m : ℕ) :
    ∃ s : ℝ, r < s ∧ s < 1 ∧ 1/2 < s^m := by
  have hp : ∀ᶠ z : ℝ in 𝓝 1, 1/2 < z^m :=
    (continuousAt_id.pow m).tendsto.eventually (lt_mem_nhds (by norm_num))
  have hs : ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 := self_mem_nhdsWithin
  exact (((lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (hs.and (hp.filter_mono nhdsWithin_le_nhds))).exists

theorem changes_tail (u : ℕ → ℝ) (M N : ℕ) (h : M ≤ N) (hu : ∀ j ≥ M, 0 < u j) :
    changes u N = changes u M := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [changes_succ,ih,step,if_neg (fun ht => not_le.mpr (hu n.succ (by omega)) ht.2),add_zero]

theorem boundary_zero (hk : k ≤ 2) (hk' : 1 ≤ k) (hr : 0 < r) (h : r < 1) :
    ∃ q, r ≤ q ∧ q < 1 ∧ row k q 0 = 0 ∧ row k q 1 ≤ 0 := by
  by_contra! hn
  obtain ⟨M,hM⟩ := row_tail hr.le h k
  let m := changes (row k r) M + 1
  obtain ⟨s,hrs,hs,hp⟩ := close_to_one h (18*m+10)
  have hs' := hr.trans hrs
  obtain ⟨J,hJ⟩ := row_tail hs'.le hs k
  let N := M + J + 18*m+1
  have hb : ∀ x ∈ Set.Icc r s, 0 < x ∧ x < 1 :=
    fun x hx => ⟨hr.trans_le hx.1,hx.2.trans_lt hs⟩
  have he : changes (row k r) N = changes (row k s) N := by
    refine changes_eq hrs.le N ?_ ?_ ?_ ?_
    · intro x hx i
      exact (row_analytic (by rw [abs_of_pos (hb x hx).1]; exact (hb x hx).2) k i).continuousAt
    · exact fun x hx => row_trio hk hk' (hb x hx).1 (hb x hx).2
    · exact fun x hx => hn x hx.1 (hb x hx).2
    · intro x hx
      exact (hJ N (by unfold N; omega) x (by rw [abs_of_pos (hb x hx).1]; exact hx.2)).ne'
  rw [changes_tail _ M N (by unfold N; omega) (fun j hj => hM j hj r (abs_of_pos hr).le)] at he
  have hl := (many_changes hk hk' hs' hs m hp).trans
    (changes_mono (row k s) (show 18*m+1 ≤ N by unfold N; omega))
  unfold m at hl
  omega

theorem genuine (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 < q) (h : q < 1)
    (hz : row k q 0 = 0) (hn : row k q 1 ≤ 0) :
    den k q = 0 ∧ 0 < num k q := by
  have ht := row_trio hk hk' hq h 0
  rw [hz] at ht
  have hs : 0 < P k 1 q * P k 2 q := by simpa [Trio,row] using ht
  change P k 1 q ≤ 0 at hn
  have hn' : P k 2 q ≤ 0 := by
    by_contra! hne
    exact not_le.mpr hs (mul_nonpos_of_nonpos_of_nonneg hn hne.le)
  change Δ k q = 0 at hz
  have he : den k q = 0 := by rw [den,hz,mul_zero]
  have hx : 0 ≤ extra k := by unfold extra; split <;> norm_num
  have hu := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hq.le hn)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (sq_nonneg q)) hn'))
  refine ⟨he,?_⟩
  rw [num,he,mul_zero,zero_add]
  exact mul_pos (by positivity) (by linarith)

theorem poles (hk : k ≤ 2) (hk' : 1 ≤ k) (hr : 0 < r) (h : r < 1) :
    ∃ q, r < q ∧ q < 1 ∧ den k q = 0 ∧ 0 < num k q := by
  obtain ⟨s,hrs,hs⟩ := exists_between h
  obtain ⟨q,hq,hq',hz,hn⟩ := boundary_zero hk hk' (hr.trans hrs) hs
  exact ⟨q,hrs.trans_le hq,hq',genuine hk hk' ((hr.trans hrs).trans_le hq) hq' hz hn⟩

end
end LocalConvex
