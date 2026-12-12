import LocalConvex.Locality

/-! Any intermediate descent level forces its own boundary zero. -/
namespace LocalConvex
noncomputable section
open Filter Topology

theorem changes_first (u : ℕ → ℝ) (N : ℕ) :
    changes u (N+1) = step (u 0) (u 1) + changes (fun i => u (i+1)) N := by
  induction N with
  | zero => rw [changes_succ]; simp [changes]
  | succ N ih => rw [changes_succ,ih,changes_succ,add_assoc]

variable {u : ℝ → ℕ → ℝ} {x : ℝ}

theorem cutoff_local (N t : ℕ)
    (hc : ∀ i, ContinuousAt (fun z => u z i) x)
    (ht : ∀ i, Trio (u x i) (u x (i+1)) (u x (i+2)))
    (hn : u x N ≠ 0)
    (hb : u x 0 = 0 → u x 1 ≤ 0 → changes (u x) N ≠ t) :
    ∀ᶠ y in 𝓝 x, changes (u y) N ≤ t ↔ changes (u x) N ≤ t := by
  by_cases hh : u x 0 = 0 → 0 < u x 1
  · filter_upwards [changes_local hc ht hh N hn] with y hy
    rw [hy]
  push_neg at hh
  obtain ⟨hz,he⟩ := hh
  have hne := hb hz he
  have htr := ht 0
  rw [hz] at htr
  have h₁ : 0 < u x 1 * u x 2 := by simpa [Trio] using htr
  cases N with
  | zero => contradiction
  | succ n =>
    have hv := changes_local (u:=fun z i => u z (i+1)) (x:=x)
      (fun i => hc (i+1)) (fun i => ht (i+1))
      (fun h => False.elim (left_ne_zero_of_mul h₁.ne' h)) n hn
    filter_upwards [hv] with y hy
    rw [changes_first,changes_first,hy,hz] -- the zeroth edge at x contributes nothing
    rw [changes_first,hz] at hne
    simp only [step,lt_self_iff_false,false_and,if_false,zero_add] at hne ⊢
    split <;> omega

theorem intermediate_change {a b : ℝ} (hab : a ≤ b) (N t : ℕ)
    (hc : ∀ x ∈ Set.Icc a b, ∀ i, ContinuousAt (fun z => u z i) x)
    (ht : ∀ x ∈ Set.Icc a b, ∀ i, Trio (u x i) (u x (i+1)) (u x (i+2)))
    (hn : ∀ x ∈ Set.Icc a b, u x N ≠ 0)
    (ha : changes (u a) N ≤ t) (hb : t < changes (u b) N) :
    ∃ x ∈ Set.Icc a b, u x 0 = 0 ∧ u x 1 ≤ 0 ∧ changes (u x) N = t := by
  by_contra! h
  let f := fun x => if changes (u x) N ≤ t then (1:ℕ) else 0
  have hf : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hh : f =ᶠ[𝓝 x] fun _ => f x := by
      filter_upwards [cutoff_local N t (hc x hx) (ht x hx) (hn x hx) (h x hx)] with y hy
      simp only [f,hy]
    exact tendsto_const_nhds.congr' hh.symm
  have he := isPreconnected_Icc.constant hf (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simp [f,ha,not_le.mpr hb] at he

end
end LocalConvex
