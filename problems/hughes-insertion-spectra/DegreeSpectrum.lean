import DegreeSpectrum.Homogeneous
import DegreeSpectrum.Length

/-!
Insertion-degree spectra over the binary alphabet.

`classification` and `finite_classification` give the necessary and
sufficient conditions. `finite_homogeneous` fixes the inserted word and
gives all bases equal length. `finite_erasure` is a concrete negative answer
to Hughes's Conjecture 1 and a positive answer to his Problem 1 (§11).
`plateau` records the failure of stabilization at the level of languages.
-/

namespace DegreeSpectrum

/-- Either empty, or a set of positive integers containing 1. -/
def Admissible (S : Degrees) : Prop := Positive S ∧ ∀ n, S n → S 1

/-- The extra restrictions on the witnesses hold even for the full
classification. Neither language uses the empty word. -/
def Realizes (S : Degrees) (A B : Language) : Prop :=
  NonemptyWords A ∧ NonemptyWords B ∧ PairwiseInitial A B ∧
  ∀ k, Spectrum A B k ↔ S k

variable {S : Degrees} {A B : Language}

theorem necessary (h : ∀ k, Spectrum A B k ↔ S k) : Admissible S := by
  constructor
  · intro n hn
    obtain ⟨w, hw⟩ := (h n).mpr hn
    exact hw.1
  · exact fun n hn => (h 1).mp ((h n).mpr hn).one

private theorem empty_realization (hs : Admissible S) (h1 : ¬ S 1) :
    ∃ A B, Finite A ∧ Finite B ∧ Realizes S A B := by
  let L : Language := fun _ => False
  have hf : Finite L := ⟨[], fun _ h => False.elim h⟩
  have hw : NonemptyWords L := fun _ h => False.elim h
  refine ⟨L, L, hf, hf, hw, hw, (fun _ _ h => False.elim h), ?_⟩
  intro k
  constructor
  · rintro ⟨w, _, ⟨u, v, hu, _⟩, _⟩
    exact False.elim hu
  · exact fun hk => False.elim (h1 (hs.2 k hk))

/-- The unrestricted classification. One and the same base language
works for every nonempty admissible spectrum, including infinite ones. -/
theorem classification (S : Degrees) :
    (∃ A B, Realizes S A B) ↔ Admissible S := by
  constructor
  · rintro ⟨A, B, _, _, _, h⟩
    exact necessary h
  intro hs
  by_cases h1 : S 1
  · exact ⟨Powers S, Bases Uncapped, powers_nonempty hs.1,
      bases_nonempty (fun _ _ h => h), powers_pairwise hs.1 _,
      uncapped_spectrum hs.1 h1⟩
  · obtain ⟨A, B, _, _, h⟩ := empty_realization hs h1
    exact ⟨A, B, h⟩

/-- Restricting to finite languages imposes precisely finiteness of the
spectrum in addition to the unrestricted necessary conditions. -/
theorem finite_classification (S : Degrees) :
    (∃ A B, Finite A ∧ Finite B ∧ Realizes S A B) ↔ Finite S ∧ Admissible S := by
  constructor
  · rintro ⟨A, B, ha, _, _, _, _, h⟩
    obtain ⟨xs, hx⟩ := finite_spectrum (B := B) ha
    exact ⟨⟨xs, fun k hk => hx k ((h k).mpr hk)⟩, necessary h⟩
  rintro ⟨hf, hs⟩
  by_cases h1 : S 1
  · obtain ⟨M, hm, hmax⟩ := hf.maximum h1
    have hp := hs.1 M hm
    exact ⟨Powers S, Bases (Capped M), powers_finite hf, capped_finite _,
      powers_nonempty hs.1, bases_nonempty (fun _ _ h => by rw [h.1]; omega),
      powers_pairwise hs.1 _, capped_spectrum hs.1 h1 hm hmax⟩
  · exact empty_realization hs h1

/-- The nonempty finite classification with a singleton inserted
language, uniform base length and identical component spectra. -/
theorem finite_homogeneous (hf : Finite S) (hs : Positive S) (h1 : S 1) :
    ∃ m B, S m ∧ (∀ n, S n → n ≤ m) ∧ Finite B ∧ NonemptyWords B ∧
      (∀ v, B v → v.length = (2*m)*(m+1) ∧ ∃ r, S r ∧ v.count true = m+r) ∧
      (∀ v, B v → ∀ k, Spectrum (Single (zeros m)) (Single v) k ↔ 0 < k ∧ k ≤ m) ∧
      ∀ k, Spectrum (Single (zeros m)) B k ↔ S k := by
  obtain ⟨m, hm, hmax⟩ := hf.maximum h1
  obtain ⟨B, hb⟩ := Homogeneous.realization hs h1 hm hmax
  exact ⟨m, B, hm, hmax, hb⟩

theorem Stage.mono {k t : Nat} {w : Word} (h : Stage A B k w) (hle : k ≤ t) :
    Stage A B t w := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.pad

/-- Degree `k+1` occurs precisely at a strict transition from stage `k`. -/
theorem strict_iff (A B : Language) (k : Nat) (hk : 0 < k) :
    (∃ w, Stage A B (k+1) w ∧ ¬ Stage A B k w) ↔ Spectrum A B (k+1) := by
  constructor
  · rintro ⟨w, hw, hnot⟩
    refine ⟨w, Nat.succ_pos _, hw, ?_⟩
    intro j _ hj
    have hne : ¬ j ≤ k := fun he => hnot (hj.mono he)
    omega
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.2.1, fun h => by have := hw.2.2 k hk h; omega⟩

/-- The hierarchy may have any prescribed pattern of strict steps. -/
theorem arbitrary_profile (P : Nat → Prop) :
    ∃ A B, NonemptyWords A ∧ NonemptyWords B ∧ PairwiseInitial A B ∧
      ∀ k, 0 < k → ((∃ w, Stage A B (k+1) w ∧ ¬ Stage A B k w) ↔ P k) := by
  let S : Degrees := fun n => n = 1 ∨ (1 < n ∧ P (n-1))
  have hs : Admissible S := by
    refine ⟨?_, fun _ _ => .inl rfl⟩
    rintro n (rfl | ⟨hn, _⟩) <;> omega
  obtain ⟨A, B, ha, hb, hi, he⟩ := (classification S).mpr hs
  refine ⟨A, B, ha, hb, hi, ?_⟩
  intro k hk
  rw [strict_iff A B k hk, he]
  simp [S, Nat.ne_of_gt hk, hk]

namespace Example

/-- Two inserted words, 0 and 000. -/
def target (k : Nat) : Prop := k = 1 ∨ k = 3

/-- Three gaps. Allow zero, two, or four base zeros, subject to the
double condition in `Bases`. This yields exactly nineteen base words. -/
def limits : Limits := fun d z => d = 3 ∧ (z = 0 ∨ z = 2 ∨ z = 4)

def inserted := Powers target
def base := Bases limits

theorem positive : Positive target := by
  intro k hk
  unfold target at hk
  omega

theorem deletion : RoomForDeletion target limits := by
  rintro n d z hn ⟨rfl, hz⟩ h
  unfold target at hn
  by_cases h7 : z+n = 7
  · exact .inr ⟨3, .inr rfl, ⟨rfl, by omega⟩, by omega, by omega⟩
  · exact .inl ⟨rfl, by omega⟩

theorem exact_set (k : Nat) : Spectrum inserted base k ↔ k = 1 ∨ k = 3 := by
  apply spectrum_iff positive (.inl rfl) _ deletion
  intro n hn
  unfold target at hn
  exact ⟨3, by omega, rfl, .inl rfl⟩

theorem finite_erasure :
    Finite inserted ∧ Finite base ∧ NonemptyWords inserted ∧ NonemptyWords base ∧
    PairwiseInitial inserted base ∧ (∀ k, Spectrum inserted base k ↔ k = 1 ∨ k = 3) := by
  refine ⟨powers_finite (finite_nats 3 ?_), finite_words 6 ?_,
    powers_nonempty positive, bases_nonempty ?_, powers_pairwise positive _, exact_set⟩
  · intro n hn
    unfold target at hn
    omega
  · rintro v ⟨⟨hl, hz⟩, _⟩
    have := gaps_size v
    omega
  · rintro d z ⟨rfl, _⟩
    decide

theorem gap : ¬ Initial (Spectrum inserted base) := by
  intro h
  have h3 := (exact_set 3).mpr (.inr rfl)
  have := (exact_set 2).mp (h 3 h3 2 (by decide) (by decide))
  omega

private theorem shape (xs : List Nat) (hl : xs.length = 3)
    (hs : xs.sum = 3) (hd : ¬ Double xs) : xs = [1,1,1] := by
  match xs with
  | [a,b,c] =>
    simp only [List.sum_cons, List.sum_nil] at hs
    simp only [double_cons] at hd
    rw [show a = 1 by omega, show b = 1 by omega, show c = 1 by omega]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

/-- The alternating word is the sole witness to the jump. -/
theorem unique_degree_three (w : Word) :
    Exact inserted base w 3 ↔ w = [false, true, false, true, false] := by
  have forward : ∀ y, Exact inserted base y 3 → y = [false, true, false, true, false] := by
    intro y hw
    have hd : ¬ Double (gaps y) := by
      intro hd
      have := exact_unique hw (stage_one (double_stage positive (.inl rfl) deletion hd hw.2.1))
      omega
    obtain ⟨_, hl⟩ := thin_stage hd hw.2.1
    obtain ⟨u, v, ⟨n, hn, rfl⟩, hv, hi⟩ := hw.2.1
    obtain ⟨t, _, g⟩ := hi.gapCost rfl
    have ht := g.bounds.2.2 (positive n hn)
    have hkt := hw.2.2 t ht ⟨zeros n, v, ⟨n, hn, rfl⟩, hv, g.insert⟩
    have htn := g.thin hd
    have hsum := g.total
    have hlen : (gaps y).length = 3 := g.length.trans hv.1.1
    have h := congrArg render (shape (gaps y) hlen (by omega) hd)
    rw [render_gaps] at h
    exact h
  refine ⟨forward w, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := (exact_set 3).mpr (.inr rfl)
  exact forward y hy ▸ hy

theorem plateau :
    (∀ w, Stage inserted base 1 w ↔ Stage inserted base 2 w) ∧
    ∃ w, Stage inserted base 3 w ∧ ¬ Stage inserted base 2 w := by
  constructor
  · intro w
    refine ⟨Stage.pad, fun hw => ?_⟩
    by_cases h1 : Stage inserted base 1 w
    · exact h1
    have h2 : Exact inserted base w 2 := by
      refine ⟨by decide, hw, ?_⟩
      intro j hj hj'
      have hne : j ≠ 1 := fun e => h1 (e ▸ hj')
      omega
    have := (exact_set 2).mp ⟨w, h2⟩
    omega
  · obtain ⟨w, hw⟩ := (exact_set 3).mpr (.inr rfl)
    exact ⟨w, hw.2.1, fun h => by have := hw.2.2 2 (by decide) h; omega⟩

end Example

end DegreeSpectrum
