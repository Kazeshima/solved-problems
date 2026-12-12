import DegreeSpectrum.Gaps

/-!
The unary-source singleton theorem and elementary estimates on gap lists.
A *double* means a gap containing at least two zeros. A binary word has
such a gap precisely when it contains two consecutive zeros.
-/

namespace DegreeSpectrum

variable {n m k t : Nat} {xs ys : List Nat} {v w : Word}

/-- Change any prescribed positive number of gaps up to both natural
bounds. We use the first `t` gaps and put the surplus in the last one. -/
theorem raise_first (xs : List Nat) (ht : 0 < t) (hn : t ≤ n) (hl : t ≤ xs.length) :
    ∃ ys, Raise n t xs ys := by
  induction t generalizing n xs with
  | zero => omega
  | succ t ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      by_cases h : t = 0
      · subst t
        have hn' : n ≠ 0 := by omega
        exact ⟨_, by simpa [charge, hn'] using Raise.cons a n (Raise.refl xs)⟩
      · cases n with
        | zero => omega
        | succ n =>
          obtain ⟨ys, g⟩ := ih xs (by omega) (Nat.le_of_succ_le_succ hn)
            (Nat.le_of_succ_le_succ hl)
          exact ⟨_, by simpa [charge, Nat.add_comm 1] using Raise.cons a 1 g⟩

theorem Raise.output (h : Raise n t (gaps v) ys) :
    Raise n t (gaps v) (gaps (render ys)) := by
  have hn : ys ≠ [] := by
    intro he
    have := h.length
    rw [he, gaps_length] at this
    simp at this
  rwa [gaps_render hn]

/-- Hughes, §11, Theorem 9, for positive powers of zero and binary bases. -/
theorem singleton_spectrum (hn : 0 < n) :
    Spectrum (Single (zeros n)) (Single v) t ↔
      0 < t ∧ t ≤ n ∧ t ≤ v.count true + 1 := by
  rw [← gaps_length]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, _, hs⟩ := (single_stage.mp hw.2.1).gapCost rfl
    obtain ⟨sn, sl, pos⟩ := hs.bounds
    have := exact_unique hw (hs.exact (pos hn))
    exact ⟨hw.1, by omega, by omega⟩
  · rintro ⟨ht, ht', hl⟩
    obtain ⟨ys, h⟩ := raise_first (gaps v) ht ht' hl
    exact ⟨_, h.output.exact ht⟩

def Double (xs : List Nat) : Prop := ∃ i ∈ xs, 2 ≤ i

theorem double_cons {a : Nat} : Double (a :: xs) ↔ 2 ≤ a ∨ Double xs := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl h
    · exact .inr ⟨i, hi, h⟩
  · rintro (ha | ⟨i, hi, h⟩)
    · exact ⟨a, List.mem_cons_self, ha⟩
    · exact ⟨i, List.mem_cons_of_mem _ hi, h⟩

theorem Double.sum (h : Double xs) : 2 ≤ xs.sum := by
  induction xs with
  | nil => simp [Double] at h
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases double_cons.mp h with ha | hx
    · omega
    · have := ih hx; omega

theorem Raise.double (h : Raise n t xs ys) (hd : Double xs) : Double ys := by
  induction h with
  | nil => exact hd
  | cons a d _ ih =>
    apply double_cons.mpr
    rcases double_cons.mp hd with ha | hx
    · left; omega
    · right; exact ih hx

/-- If every output gap has size at most one, each zero contributed by
the inserted word has its own gap. -/
theorem Raise.thin (h : Raise n t xs ys) (hd : ¬ Double ys) : t = n := by
  induction h with
  | nil => rfl
  | cons a d _ ih =>
    have h₁ : ¬ 2 ≤ a+d := fun he => hd (double_cons.mpr (.inl he))
    have h₂ : ¬ Double _ := fun he => hd (double_cons.mpr (.inr he))
    rw [ih h₂]
    simp only [charge]
    split <;> omega

/-- Pigeonhole bound on the largest zero run. -/
theorem large_entry (h : m * xs.length < xs.sum) : ∃ a ∈ xs, m+1 ≤ a := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : m+1 ≤ a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rw [List.length_cons, Nat.mul_succ, List.sum_cons] at h
      obtain ⟨b, hb, h'⟩ := ih (by omega)
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

theorem double_of_large (h : xs.length < xs.sum) : Double xs :=
  large_entry (m := 1) (by simpa using h)

theorem Raise.preserve (a : Nat) (h : Raise n t xs ys) :
    Raise n t (a :: xs) (a :: ys) := by
  simpa [charge] using Raise.cons a 0 h

theorem remove_head (a : Nat) (xs : List Nat) (hn : 0 < n) (ha : n ≤ a) :
    Raise n 1 ((a-n) :: xs) (a :: xs) := by
  have hne : n ≠ 0 := by omega
  simpa [charge, hne, Nat.sub_add_cancel ha] using Raise.cons (a-n) n (Raise.refl xs)

/-- A run of length at least `n` permits deleting a single block of `n` zeros. -/
theorem remove_block (hn : 0 < n) (h : ∃ a ∈ ys, n ≤ a) :
    ∃ xs, Raise n 1 xs ys := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    obtain ⟨b, hb, hle⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, remove_head b ys hn hle⟩
    · obtain ⟨xs, hxs⟩ := ih ⟨b, hb, hle⟩
      exact ⟨_, hxs.preserve a⟩

/-- Reserve two zeros in one gap. When at least three zeros are present,
some zero can be deleted without disturbing the reserved pair. -/
theorem remove_spare (hd : Double ys) (h : 3 ≤ ys.sum) :
    ∃ xs, Raise 1 1 xs ys ∧ Double xs := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    rw [List.sum_cons] at h
    by_cases ha : 3 ≤ a
    · exact ⟨_, remove_head a ys (by decide) (by omega),
        double_cons.mpr (.inl (by omega))⟩
    by_cases he : a = 2
    · have ht : 0 * ys.length < ys.sum := by simp; omega
      obtain ⟨xs, hxs⟩ := remove_block (n := 1) (by decide) (large_entry ht)
      exact ⟨_, hxs.preserve a, double_cons.mpr (.inl (by omega))⟩
    have hd' : Double ys := (double_cons.mp hd).resolve_left (by omega)
    by_cases hz : a = 0
    · obtain ⟨xs, hxs, hh⟩ := ih hd' (by omega)
      exact ⟨_, hxs.preserve a, double_cons.mpr (.inr hh)⟩
    · exact ⟨_, remove_head a ys (by decide) (by omega), double_cons.mpr (.inr hd')⟩

end DegreeSpectrum
