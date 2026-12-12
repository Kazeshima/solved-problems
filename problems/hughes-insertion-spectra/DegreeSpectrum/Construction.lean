import DegreeSpectrum.Packing

/-!
Realizing a prescribed degree set over the binary alphabet.

The inserted language offers exactly the allowed powers of zero. The
base language reserves all gaps of size zero for the high-degree witnesses.
Any base with positive zero count must contain a double. Additional limits
on the numbers of gaps and zeros give a finite construction.
-/

namespace DegreeSpectrum

abbrev Limits := Nat → Nat → Prop

def Powers (S : Degrees) (u : Word) : Prop := ∃ n, S n ∧ u = zeros n

def Bases (ok : Limits) (v : Word) : Prop :=
  ok (gaps v).length (gaps v).sum ∧ ((gaps v).sum = 0 ∨ Double (gaps v))

def Capped (M : Nat) : Limits := fun d z => d = M+1 ∧ z ≤ (M+1)*(M+1)

def Uncapped : Limits := fun d _ => 2 ≤ d

variable {S : Degrees} {ok : Limits} {n t k M : Nat}
  {xs ys : List Nat} {u v w : Word}

theorem powers_nonempty (hs : Positive S) : NonemptyWords (Powers S) := by
  rintro u ⟨n, hn, rfl⟩ h
  have : n = 0 := by simpa [zeros] using congrArg List.length h
  exact (Nat.ne_of_gt (hs n hn)) this

theorem bases_nonempty (h : ∀ d z, ok d z → 2 ≤ d) : NonemptyWords (Bases ok) := by
  rintro v ⟨hv, _⟩ rfl
  have : 2 ≤ 1 := h _ _ hv
  omega

theorem powers_finite (hs : Finite S) : Finite (Powers S) := by
  obtain ⟨bound, hbound⟩ := hs.bound (fun n => n)
  apply finite_words bound
  rintro u ⟨n, hn, rfl⟩
  simpa [zeros] using hbound n hn

theorem capped_finite (M : Nat) : Finite (Bases (Capped M)) := by
  apply finite_words (M + (M+1)*(M+1))
  rintro v ⟨⟨hl, hs⟩, _⟩
  have := gaps_size v
  omega

theorem powers_pairwise (hs : Positive S) (B : Language) :
    PairwiseInitial (Powers S) B := by
  rintro u v ⟨n, hn, rfl⟩ _ k hk t ht htk
  obtain ⟨_, hkn, hkl⟩ := (singleton_spectrum (hs n hn)).mp hk
  exact (singleton_spectrum (hs n hn)).mpr ⟨ht, Nat.le_trans htk hkn, Nat.le_trans htk hkl⟩

/-- Spending one slot per zero, with distinct changed gaps in an empty
gap vector, yields only gaps of size zero or one. -/
theorem Raise.sparse (h : Raise n t xs ys) (ht : t = n) (hz : xs.sum = 0) :
    ¬ Double ys := by
  induction h with
  | nil => simp [Double]
  | cons a d rest ih =>
    have hb := rest.bounds.1
    have hc : charge d ≤ d := by simp only [charge]; split <;> omega
    rw [List.sum_cons] at hz
    intro hd
    rcases double_cons.mp hd with ha | hd
    · simp only [charge] at ht
      split at ht <;> omega
    · exact ih (by omega) (by omega) hd

/-- In a thin output, every zero must have come from the inserted word.
This statement quantifies over all possible source pairs. -/
theorem thin_stage (hd : ¬ Double (gaps w)) (h : Stage (Powers S) (Bases ok) k w) :
    S (gaps w).sum ∧ (gaps w).sum ≤ k := by
  obtain ⟨u, v, ⟨n, hn, rfl⟩, ⟨_, hb⟩, hw⟩ := h
  obtain ⟨t, htk, g⟩ := hw.gapCost rfl
  have hz : (gaps v).sum = 0 := hb.resolve_right (fun h => hd (g.double h))
  have hs : (gaps w).sum = n := by rw [g.total, hz, Nat.zero_add]
  rw [hs]
  exact ⟨hn, (g.thin hd) ▸ htk⟩

/-- Choose a base with no zeros, then put the `n` zeros in distinct gaps. -/
theorem realize_thin (hn : S n) (hp : 0 < n) (room : ∃ d, n ≤ d ∧ ok d 0) :
    Spectrum (Powers S) (Bases ok) n := by
  obtain ⟨d, hd, he⟩ := room
  let v : Word := List.replicate (d-1) true
  have hl : (gaps v).length = d := by
    rw [gaps_length, List.count_replicate_self]
    omega
  have hz : (gaps v).sum = 0 := by
    rw [gaps_sum, List.count_eq_zero]
    simp [v, List.mem_replicate]
  have hv : Bases ok v := ⟨by rwa [hl, hz], .inl hz⟩
  obtain ⟨ys, g⟩ := raise_first (gaps v) hp (Nat.le_refl n) (by omega)
  have f := g.output
  refine ⟨render ys, hp, ⟨zeros n, v, ⟨n, hn, rfl⟩, hv, f.insert⟩, ?_⟩
  intro k _ h
  have := (thin_stage (f.sparse rfl hz) h).2
  rw [f.total, hz, Nat.zero_add] at this
  exact this

private theorem from_deletion (hn : S n) (g : Raise n 1 xs (gaps w))
    (hl : ok (gaps w).length ((gaps w).sum - n)) (hb : xs.sum = 0 ∨ Double xs) :
    Stage (Powers S) (Bases ok) 1 w := by
  have hne : xs ≠ [] := by
    intro e
    have := g.length
    rw [e, gaps_length] at this
    simp at this
  have hv : Bases ok (render xs) := by
    unfold Bases
    rw [gaps_render hne]
    rw [g.length, g.total, Nat.add_sub_cancel] at hl
    exact ⟨hl, hb⟩
  refine ⟨zeros n, render xs, ⟨n, hn, rfl⟩, hv, ?_⟩
  simpa only [render_gaps] using g.realize

/-- For at least three zeros, first try deleting a spare zero. If that
leaves too many zeros for the base, the alternative provides an allowed
block size `m` with room for a double even after deleting the block. -/
def RoomForDeletion (S : Degrees) (ok : Limits) : Prop :=
  ∀ n d z, S n → ok d z → 3 ≤ z+n →
    ok d (z+n-1) ∨
      ∃ m, S m ∧ ok d (z+n-m) ∧ (m-1)*d < z+n ∧ d < z+n-m

theorem double_stage (hs : Positive S) (h1 : S 1) (hr : RoomForDeletion S ok)
    (hd : Double (gaps w)) (h : Stage (Powers S) (Bases ok) k w) :
    Stage (Powers S) (Bases ok) 1 w := by
  obtain ⟨u, v, ⟨n, hn, rfl⟩, ⟨hok, hb⟩, hw⟩ := h
  obtain ⟨t, _, g⟩ := hw.gapCost rfl
  have hp := hs n hn
  have hsum := g.total
  have hlen := g.length
  have h2 := hd.sum
  by_cases he : (gaps w).sum = 2
  · -- The two zeros form the entire inserted word. One base zero is forbidden.
    have hz : (gaps v).sum = 0 := by
      rcases hb with hz | hb
      · exact hz
      · have := hb.sum; omega
    have hn' : S 2 := (show n = 2 by omega) ▸ hn
    obtain ⟨xs, f⟩ := remove_block (n := 2) (by decide) hd
    apply from_deletion hn' f
    · rw [hlen, hsum, show n = 2 by omega, Nat.add_sub_cancel]
      exact hok
    · have := f.total; left; omega
  have h3 : 3 ≤ (gaps w).sum := by omega
  have hk := hr n _ _ hn hok (by omega)
  rw [← hsum, ← hlen] at hk
  rcases hk with hspare | ⟨m, hm, hfit, hrun, hlarge⟩
  · obtain ⟨xs, f, hx⟩ := remove_spare hd h3
    exact from_deletion h1 f hspare (.inr hx)
  · have hm' := hs m hm
    have hblock := large_entry hrun
    rw [Nat.sub_add_cancel hm'] at hblock
    obtain ⟨xs, f⟩ := remove_block hm' hblock
    apply from_deletion hm f hfit
    right
    apply double_of_large
    rw [f.length, f.total, Nat.add_sub_cancel] at hlarge
    exact hlarge

theorem spectrum_iff (hs : Positive S) (h1 : S 1)
    (room : ∀ n, S n → ∃ d, n ≤ d ∧ ok d 0) (hr : RoomForDeletion S ok) (k : Nat) :
    Spectrum (Powers S) (Bases ok) k ↔ S k := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases hd : Double (gaps w)
    · have h := stage_one (double_stage hs h1 hr hd hw.2.1)
      rw [exact_unique hw h]
      exact h1
    · obtain ⟨hn, hl⟩ := thin_stage hd hw.2.1
      obtain ⟨u, v, ⟨n, hn', rfl⟩, hv, hi⟩ := hw.2.1
      obtain ⟨t, _, g⟩ := hi.gapCost rfl
      have ht := g.bounds.2.2 (hs n hn')
      have hkt := hw.2.2 t ht ⟨zeros n, v, ⟨n, hn', rfl⟩, hv, g.insert⟩
      have htn := g.thin hd
      have hsum := g.total
      rwa [show k = (gaps w).sum by omega]
  · exact fun hk => realize_thin hk (hs k hk) (room k hk)

theorem capped_spectrum (hs : Positive S) (h1 : S 1) (hm : S M)
    (hmax : ∀ n, S n → n ≤ M) (k : Nat) :
    Spectrum (Powers S) (Bases (Capped M)) k ↔ S k := by
  apply spectrum_iff hs h1
  · intro n hn
    exact ⟨M+1, Nat.le_succ_of_le (hmax n hn), rfl, Nat.zero_le _⟩
  · rintro n d z hn ⟨rfl, hz⟩ _
    have hn' := hmax n hn
    by_cases h : z+n-1 ≤ (M+1)*(M+1)
    · left; exact ⟨rfl, h⟩
    right
    have hsmall := Nat.mul_le_mul_right (M+1) (show M-1 ≤ M+1 by omega)
    have hbig := Nat.mul_le_mul_right (M+1) (show 2 ≤ M+1 by have := hs M hm; omega)
    rw [Nat.two_mul] at hbig
    exact ⟨M, hm, ⟨rfl, by omega⟩, by omega, by omega⟩

theorem uncapped_spectrum (hs : Positive S) (h1 : S 1) (k : Nat) :
    Spectrum (Powers S) (Bases Uncapped) k ↔ S k := by
  apply spectrum_iff hs h1
  · exact fun n _ => ⟨n+2, by omega, show 2 ≤ n+2 by omega⟩
  · exact fun _ _ _ _ h _ => .inl h

end DegreeSpectrum
