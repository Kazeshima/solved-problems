import Std

/-!
Bounded insertion, in the order of Hughes, §2. An insertion uses exactly
`k` slots. An empty inserted piece consumes a slot as well. The auxiliary
stage zero has only a base factor. The spectrum uses positive stages only.

The alphabet is binary throughout. Words are actual lists of letters,
with `false` denoting 0 and `true` denoting 1.
-/

namespace DegreeSpectrum

abbrev Word := List Bool
abbrev Language := Word → Prop
abbrev Degrees := Nat → Prop

/-- `Insert k u v w` reads an initial base factor `x` followed by an
inserted factor `y`, then recurses on the two remaining source words. -/
inductive Insert : Nat → Word → Word → Word → Prop
  | zero (v : Word) : Insert 0 [] v v
  | step {k u v w} (x y : Word) (rest : Insert k u v w) :
      Insert (k+1) (y ++ u) (x ++ v) (x ++ (y ++ w))

def Stage (A B : Language) (k : Nat) (w : Word) : Prop :=
  ∃ u v, A u ∧ B v ∧ Insert k u v w

def Exact (A B : Language) (w : Word) (k : Nat) : Prop :=
  0 < k ∧ Stage A B k w ∧ ∀ j, 0 < j → Stage A B j w → k ≤ j

def Spectrum (A B : Language) (k : Nat) : Prop := ∃ w, Exact A B w k

def Single (v : Word) : Language := fun x => x = v

def Initial (S : Degrees) : Prop := ∀ n, S n → ∀ k, 0 < k → k ≤ n → S k

def PairwiseInitial (A B : Language) : Prop :=
  ∀ u v, A u → B v → Initial (Spectrum (Single u) (Single v))

/-- A finite cover by a list, equivalent to finiteness of the set. -/
def Finite {α : Type} (P : α → Prop) : Prop :=
  ∃ xs : List α, ∀ x, P x → x ∈ xs

def NonemptyWords (L : Language) : Prop := ∀ x, L x → x ≠ []

def Positive (S : Degrees) : Prop := ∀ n, S n → 0 < n

theorem single_stage {k u v w} :
    Stage (Single u) (Single v) k w ↔ Insert k u v w := by
  constructor
  · rintro ⟨x, y, (hx : x = u), (hy : y = v), h⟩
    exact hx ▸ hy ▸ h
  · exact fun h => ⟨u, v, rfl, rfl, h⟩

theorem Insert.prefixBase {k u v w} (p : Word) (h : Insert k u v w) :
    Insert k u (p ++ v) (p ++ w) := by
  cases h with
  | zero => exact .zero _
  | step x y rest =>
    simpa only [List.append_assoc] using Insert.step (p ++ x) y rest

theorem Insert.pad {k u v w} (h : Insert k u v w) : Insert (k+1) u v w :=
  Insert.step [] [] h

theorem Stage.pad {A B k w} (h : Stage A B k w) : Stage A B (k+1) w := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ⟨u, v, hu, hv, h.pad⟩

theorem Insert.compact {k u v w} (h : Insert k u v w) :
    ∃ j, j ≤ u.length ∧ Insert j u v w := by
  induction h with
  | zero v => exact ⟨0, Nat.le_refl _, .zero v⟩
  | @step k u v w x y rest ih =>
    obtain ⟨j, hj, hj'⟩ := ih
    cases y with
    | nil => exact ⟨j, hj, hj'.prefixBase x⟩
    | cons a y =>
      refine ⟨j+1, ?_, .step x (a :: y) hj'⟩
      simp only [List.length_append, List.length_cons]
      omega

theorem Exact.bound {A B k w} (h : Exact A B w k) :
    ∃ u, A u ∧ k ≤ u.length + 1 := by
  obtain ⟨u, v, hu, hv, ins⟩ := h.2.1
  obtain ⟨t, ht, ht'⟩ := ins.compact
  have := h.2.2 (t+1) (Nat.succ_pos _) ⟨u, v, hu, hv, ht'.pad⟩
  exact ⟨u, hu, by omega⟩

theorem stage_one {A B w} (h : Stage A B 1 w) : Exact A B w 1 :=
  ⟨Nat.zero_lt_succ _, h, fun _ hj _ => hj⟩

theorem Spectrum.one {A B r} (h : Spectrum A B r) : Spectrum A B 1 := by
  obtain ⟨w, _, ⟨u, v, hu, hv, _⟩, _⟩ := h
  refine ⟨u ++ v, stage_one ⟨u, v, hu, hv, ?_⟩⟩
  simpa using Insert.step [] u (Insert.zero v)

theorem exact_unique {A B w r s} (hr : Exact A B w r) (hs : Exact A B w s) : r = s :=
  Nat.le_antisymm (hr.2.2 s hs.1 hs.2.1) (hs.2.2 r hr.1 hr.2.1)

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

private theorem mem_words (n : Nat) (w : Word) (h : w.length ≤ n) : w ∈ words n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [this, words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      have hw : w ∈ words n := ih w (Nat.le_of_succ_le_succ h)
      cases a <;> simp [words, hw]

theorem finite_words {A : Language} (n : Nat) (h : ∀ w, A w → w.length ≤ n) : Finite A :=
  ⟨words n, fun w hw => mem_words n w (h w hw)⟩

theorem finite_nats {S : Degrees} (n : Nat) (h : ∀ k, S k → k ≤ n) : Finite S :=
  ⟨List.range (n+1), fun k hk => List.mem_range.mpr (Nat.lt_succ_of_le (h k hk))⟩

theorem Finite.bound {α : Type} {P : α → Prop} (hp : Finite P) (f : α → Nat) :
    ∃ n, ∀ x, P x → f x ≤ n := by
  obtain ⟨xs, hxs⟩ := hp
  suffices h : ∀ x ∈ xs, f x ≤ (xs.map f).sum from
    ⟨_, fun x hx => h x (hxs x hx)⟩
  clear hxs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih x hx) (Nat.le_add_left _ _)

/-- A finite inserted language alone suffices for a finite degree spectrum. -/
theorem finite_spectrum {A B} (h : Finite A) : Finite (Spectrum A B) := by
  obtain ⟨M, hM⟩ := h.bound List.length
  apply finite_nats (M+1)
  rintro k ⟨w, hw⟩
  obtain ⟨u, hu, hk⟩ := hw.bound
  exact Nat.le_trans hk (Nat.succ_le_succ (hM u hu))

/-- A finite subset of the natural numbers that contains 1 has a maximum. -/
theorem Finite.maximum {S : Degrees} (hs : Finite S) (h1 : S 1) :
    ∃ M, S M ∧ ∀ n, S n → n ≤ M := by
  obtain ⟨M, hM⟩ := hs.bound (fun n => n)
  change ∀ n, S n → n ≤ M at hM
  induction M with
  | zero => have := hM 1 h1; omega
  | succ M ih =>
    by_cases h : S (M+1)
    · exact ⟨M+1, h, hM⟩
    · apply ih
      intro n hn
      have := hM n hn
      have ne : n ≠ M+1 := fun e => h (e ▸ hn)
      omega

end DegreeSpectrum
