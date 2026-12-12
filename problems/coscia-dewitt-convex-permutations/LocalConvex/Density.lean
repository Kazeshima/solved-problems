import LocalConvex.Poles
import Mathlib.Tactic.Choose
import LocalConvex.Threshold

/-! A quantitative lower bound for the number of distinct poles. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {k m : ℕ} {s : ℝ}

theorem row_origin (hk : k ≤ 2) (hk' : 1 ≤ k) (i : ℕ) : row k 0 i = 1 := by
  cases i with
  | zero =>
    have hh := delta_total hk hk' (le_refl 0) (by norm_num)
    simpa [row,total,T] using hh
  | succ i =>
    have hh := normalized hk hk' (le_refl 0) (by norm_num) (i+1)
    simpa [row,B,total,T] using hh.symm

theorem distinct_poles (hk : k ≤ 2) (hk' : 1 ≤ k)
    (hs : 0 < s) (h : s < 1) (hm : 1/2 < s^(18*m+10)) :
    ∃ w : Fin m → ℝ, Function.Injective w ∧
      ∀ j, 0 < w j ∧ w j < s ∧ den k (w j) = 0 ∧ 0 < num k (w j) := by
  obtain ⟨J,hJ⟩ := row_tail hs.le h k
  let N := J + 18*m+1
  have ha : changes (row k 0) N = 0 := by
    rw [changes_tail _ 0 N (by omega) (by intro j _; rw [row_origin hk hk']; norm_num)]
    simp [changes]
  have hb := (many_changes hk hk' hs h m hm).trans
    (changes_mono (row k s) (show 18*m+1 ≤ N by unfold N; omega))
  have hc : ∀ x ∈ Set.Icc (0:ℝ) s, |x| ≤ s :=
    fun x hx => (abs_of_nonneg hx.1).le.trans hx.2
  have ht : ∀ x ∈ Set.Icc (0:ℝ) s, ∀ i,
      Trio (row k x i) (row k x (i+1)) (row k x (i+2)) := by
    intro x hx i
    rcases hx.1.eq_or_lt with rfl | hx'
    · exact .inl (by rw [row_origin hk hk',row_origin hk hk']; norm_num)
    · exact row_trio hk hk' hx' (hx.2.trans_lt h) i
  have hw : ∀ j : Fin m, ∃ x ∈ Set.Icc (0:ℝ) s, row k x 0 = 0 ∧ row k x 1 ≤ 0 ∧
      changes (row k x) N = j.val := by
    intro j
    refine intermediate_change hs.le N j.val ?_ ht ?_ (by omega) (j.isLt.trans_le hb)
    · exact fun x hx i => (row_analytic ((hc x hx).trans_lt h) k i).continuousAt
    · exact fun x hx => (hJ N (by unfold N; omega) x (hc x hx)).ne'
  choose w hw₁ hw₂ hw₃ hw₄ using hw
  refine ⟨w,?_,?_⟩
  · intro j l he
    exact Fin.ext ((hw₄ j).symm.trans ((congrArg (fun x => changes (row k x) N) he).trans (hw₄ l)))
  · intro j
    have hl : 0 < w j := by
      refine lt_of_le_of_ne (hw₁ j).1 ?_
      intro he
      have hz := hw₂ j
      rw [← he,row_origin hk hk'] at hz
      norm_num at hz
    have hr : w j < s := by
      refine lt_of_le_of_ne (hw₁ j).2 ?_
      intro he
      have hh := hw₄ j
      rw [he] at hh
      omega
    exact ⟨hl,hr,genuine hk hk' hl (hr.trans h) (hw₂ j) (hw₃ j)⟩

end
end LocalConvex
