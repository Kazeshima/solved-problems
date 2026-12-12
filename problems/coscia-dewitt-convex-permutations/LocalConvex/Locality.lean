import LocalConvex.Variation
import Mathlib.Topology.Order.IntermediateValue

/-! Continuity of a descent count with a boundary zero. -/
namespace LocalConvex
noncomputable section
open Filter Topology

variable {u : ℝ → ℕ → ℝ} {x : ℝ}

theorem signs {f : ℝ → ℝ} (hf : ContinuousAt f x) (h : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < f x := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hf.tendsto.eventually (gt_mem_nhds h)] with y hy
    exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr h.le)
  · filter_upwards [hf.tendsto.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_true hy h

theorem changes_local
    (hc : ∀ i, ContinuousAt (fun z => u z i) x)
    (ht : ∀ i, Trio (u x i) (u x (i+1)) (u x (i+2)))
    (hb : u x 0 = 0 → 0 < u x 1) (N : ℕ) (h : u x N ≠ 0) :
    ∀ᶠ y in 𝓝 x, changes (u y) N = changes (u x) N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => simp [changes]
    | succ n =>
      by_cases hn : u x n ≠ 0
      · filter_upwards [ih n (by omega) hn,signs (hc n) hn,signs (hc (n+1)) h] with y hi h₁ h₂
        have h₂' : u y (n+1) ≤ 0 ↔ u x (n+1) ≤ 0 := by
          simpa only [not_lt] using not_congr h₂
        rw [changes_succ,changes_succ,hi]
        simp only [step,h₁,h₂']
      · push_neg at hn
        cases n with
        | zero =>
          filter_upwards [(hc 1).tendsto.eventually (lt_mem_nhds (hb hn))] with y hy
          rw [changes_succ,changes_succ]
          simp [changes,step,not_le.mpr hy,not_le.mpr (hb hn)]
        | succ m =>
          have ha := ht m
          rw [hn] at ha
          have hr := ha.zero
          have hl := left_ne_zero_of_mul hr.ne
          filter_upwards [ih m (by omega) hl,signs (hc m) hl,
            ((hc m).mul (hc (m+2))).tendsto.eventually (gt_mem_nhds hr)] with y hi hs hp
          rw [changes_succ,changes_succ,changes_succ,changes_succ,
              add_assoc (changes (u y) m),add_assoc (changes (u x) m),hi,step_two hp,step_two hr]
          simp only [hs]

theorem changes_eq {r s : ℝ} (hrs : r ≤ s) (N : ℕ)
    (hc : ∀ x ∈ Set.Icc r s, ∀ i, ContinuousAt (fun z => u z i) x)
    (ht : ∀ x ∈ Set.Icc r s, ∀ i, Trio (u x i) (u x (i+1)) (u x (i+2)))
    (hb : ∀ x ∈ Set.Icc r s, u x 0 = 0 → 0 < u x 1)
    (hn : ∀ x ∈ Set.Icc r s, u x N ≠ 0) : changes (u r) N = changes (u s) N := by
  have hc' : ContinuousOn (fun x => changes (u x) N) (Set.Icc r s) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hh := changes_local (hc x hx) (ht x hx) (hb x hx) N (hn x hx)
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hh)
  exact isPreconnected_Icc.constant hc' ⟨le_rfl,hrs⟩ ⟨hrs,le_rfl⟩

end
end LocalConvex
