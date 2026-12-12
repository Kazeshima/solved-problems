import MirrorSchur.StrictMinor

/-! Finding a strict minor at a prescribed order. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem insert_in_support {k : ℕ} (hk : 0 < k) {s : Finset ι} (hs : s.card = k)
    {p : ι → Prop} (hp : ∀ i ∈ s, p i) {j : ι} (hj : p j) :
    ∃ t ∈ powersetCard k (univ : Finset ι), j ∈ t ∧ ∀ i ∈ t, p i := by
  by_cases a : j ∈ s
  · exact ⟨s, mem_powersetCard.mpr ⟨subset_univ _,hs⟩,a,hp⟩
  obtain ⟨i,hi⟩ := card_pos.mp (hs.symm ▸ hk : 0 < s.card)
  refine ⟨insert j (s.erase i), mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self _ _,?_⟩
  · rw [card_insert_of_not_mem (by simp [a]), card_erase_of_mem hi, hs]
    omega
  intro l hl
  rcases mem_insert.mp hl with rfl|b
  · exact hj
  exact hp _ (mem_of_mem_erase b)

theorem strict_diag {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {Q : Mat ι} (h : Q.PosSemidef)
    (hz : ∀ i, d i = 0 → ∀ j, Q j i = 0) (j : ι) (hj : 0 < (Q j j).re)
    {k : ℕ} (hk : 0 < k) (he : 0 < e (diagonal (fun i => (d i:ℂ)) + Q) k) :
    |e (diagonal (fun i => (d i:ℂ)) - Q) k| < e (diagonal (fun i => (d i:ℂ)) + Q) k := by
  let D := diagonal (fun i => (d i:ℂ))
  have a : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    simpa [Complex.nonneg_iff] using hd i
  rw [e_eq] at he
  obtain ⟨s,hs,hn⟩ := exists_ne_zero_of_sum_ne_zero he.ne'
  have ps (i : ι) (hi : i ∈ s) : 0 < d i := by
    refine (hd i).lt_of_ne ?_
    intro z
    have e : (minor (D+Q) s).det = 0 := by
      apply det_eq_zero_of_column_eq_zero (⟨i,hi⟩ : s)
      intro l
      change D l.val i + Q l.val i = 0
      rw [hz i z.symm, add_zero]
      unfold D
      rw [diagonal_apply]
      split
      · rename_i hli
        rw [hli, ← z, Complex.ofReal_zero]
      rfl
    exact hn (congrArg Complex.re e)
  have pj : 0 < d j := (hd _).lt_of_ne fun e => hj.ne' (congrArg Complex.re (hz j e.symm j))
  obtain ⟨t,ht,htj,hpt⟩ := insert_in_support hk (p := fun i => 0 < d i)
    (mem_powersetCard.mp hs).2 ps pj
  rw [e_eq, e_eq]
  refine (abs_sum_le_sum_abs _ _).trans_lt (sum_lt_sum ?_ ⟨t,ht,?_⟩)
  · intro l _
    exact (Complex.abs_re_le_norm _).trans (det_abs_sub (psd_minor a l) (psd_minor h l))
  have diag : minor D t = diagonal (fun i : t => (d i.val : ℂ)) :=
    submatrix_diagonal _ _ Subtype.val_injective
  change |(minor D t - minor Q t).det.re| < (minor D t + minor Q t).det.re
  rw [diag]
  exact strict_det (d := fun i : t => d i.val) (fun i => hpt _ i.2)
    (psd_minor h t) ⟨j,htj⟩ hj

end
end MirrorSchur
