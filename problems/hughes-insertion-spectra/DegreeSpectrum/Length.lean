import DegreeSpectrum.Core

/-!
Sharp lower bound on the length of a witness above a gap.
The two sources in every representation of a degree-r word (r ≥ 2)
have at least r and r−1 letters, respectively.
-/

namespace DegreeSpectrum

variable {k r : Nat} {u v w : Word} {A B : Language}

theorem Insert.length (h : Insert k u v w) : w.length = u.length + v.length := by
  induction h with
  | zero => simp
  | step _ _ _ ih => simp only [List.length_append]; omega

/-- Split off the initial base factor. The remainder starts with an
insertion slot, so an arbitrary prefix of the inserted word can be
absorbed into that slot. Empty base factors between slots are merged. -/
private theorem leading_slot (h : Insert k u v w) :
    ∃ x v' w' t, v = x ++ v' ∧ w = x ++ w' ∧ 0 < t ∧ t ≤ v'.length+1 ∧
      ∀ p : Word, Insert t (p ++ u) v' (p ++ w') := by
  induction h with
  | zero v =>
    refine ⟨[], v, v, 1, rfl, rfl, by decide, by omega, ?_⟩
    exact fun p => Insert.step [] p (.zero v)
  | @step k u v w x y rest ih =>
    obtain ⟨z, v', w', t, rfl, rfl, ht, hl, hslot⟩ := ih
    cases z with
    | nil =>
      refine ⟨x, v', y ++ w', t, rfl, rfl, ht, hl, ?_⟩
      intro p
      simpa only [List.append_assoc] using hslot (p ++ y)
    | cons a z =>
      refine ⟨x, (a :: z) ++ v', y ++ ((a :: z) ++ w'), t+1,
        rfl, rfl, by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]; omega
      · intro p
        have h' : Insert t u ((a :: z) ++ v') ((a :: z) ++ w') :=
          (hslot []).prefixBase (a :: z)
        simpa only [List.nil_append, List.append_assoc] using Insert.step [] (p ++ y) h'

theorem Exact.sources (hw : Exact A B w r) (hr : 1 < r)
    (hu : A u) (hv : B v) (h : Insert k u v w) :
    r ≤ u.length ∧ r ≤ v.length + 1 := by
  constructor
  · obtain ⟨s, hs, hs'⟩ := h.compact
    by_cases hz : s = 0
    · have := hw.2.2 (s+1) (Nat.succ_pos _) ⟨u, v, hu, hv, hs'.pad⟩
      omega
    · exact Nat.le_trans (hw.2.2 s (by omega) ⟨u, v, hu, hv, hs'⟩) hs
  · obtain ⟨x, v', w', t, rfl, rfl, ht, hl, hslot⟩ := leading_slot h
    have := hw.2.2 t ht ⟨u, x ++ v', hu, hv, (hslot []).prefixBase x⟩
    rw [List.length_append]
    omega

theorem Exact.min_length (hw : Exact A B w r) (hr : 1 < r) :
    2*r ≤ w.length+1 := by
  obtain ⟨u, v, hu, hv, h⟩ := hw.2.1
  obtain ⟨hl, hr'⟩ := hw.sources hr hu hv h
  rw [h.length]
  omega

theorem above_gap_min_length (hk : 0 < k) (hm : ¬ Spectrum A B k)
    (hr : k < r) (hw : Exact A B w r) : 2 ≤ k ∧ 3 ≤ r ∧ 5 ≤ w.length := by
  have he : Spectrum A B 1 := Spectrum.one ⟨w, hw⟩
  have hne : k ≠ 1 := by intro h; exact hm (h.symm ▸ he)
  have := hw.min_length (by omega)
  omega

end DegreeSpectrum
