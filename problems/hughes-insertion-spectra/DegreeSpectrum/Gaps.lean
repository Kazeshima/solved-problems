import DegreeSpectrum.Core

/-!
Run lengths between successive ones, including the two end gaps. Each
binary word has exactly one such nonempty list of natural numbers.

`Raise n t x y` records a coordinatewise increase with total increment `n`
and exactly `t` changed coordinates. We prove that it describes precisely
the effect of inserting `n` zeros, including the least number of slots.
-/

namespace DegreeSpectrum

abbrev zeros (n : Nat) : Word := List.replicate n false

def bump (d : Nat) : List Nat → List Nat
  | [] => []
  | a :: xs => (a+d) :: xs

def gaps : Word → List Nat
  | [] => [0]
  | false :: v => bump 1 (gaps v)
  | true :: v => 0 :: gaps v

private def following (xs : List Nat) : Word :=
  (xs.map (fun x => true :: zeros x)).flatten

def render : List Nat → Word
  | [] => []
  | a :: xs => zeros a ++ following xs

@[simp] theorem gaps_ne_nil (v : Word) : gaps v ≠ [] := by
  induction v with
  | nil => simp [gaps]
  | cons a v ih =>
    cases a with
    | true => simp [gaps]
    | false =>
      rw [gaps]
      cases he : gaps v with
      | nil => contradiction
      | cons => simp [bump]

@[simp] theorem bump_zero (xs : List Nat) : bump 0 xs = xs := by
  cases xs <;> rfl

theorem gaps_zeros (n : Nat) (v : Word) :
    gaps (zeros n ++ v) = bump n (gaps v) := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    rw [zeros, List.replicate_succ, List.cons_append, gaps, ih]
    cases gaps v <;> simp [bump, Nat.add_assoc]

@[simp] theorem gaps_render {xs : List Nat} (h : xs ≠ []) : gaps (render xs) = xs := by
  have aux : ∀ l, gaps (following l) = 0 :: l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change gaps (true :: (zeros a ++ following l)) = _
      rw [gaps, gaps_zeros, ih]
      simp [bump]
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [render, gaps_zeros, aux]
    simp [bump]

@[simp] theorem render_gaps (w : Word) : render (gaps w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hn := gaps_ne_nil w
    cases he : gaps w with
    | nil => contradiction
    | cons a xs =>
      rw [he] at ih
      cases b with
      | true =>
        rw [gaps, he]
        exact congrArg (true :: ·) ih
      | false =>
        rw [gaps, he, bump, render, zeros, List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) ih

theorem gaps_length (v : Word) : (gaps v).length = v.count true + 1 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b with
    | true => simp [gaps, List.count_cons, ih]
    | false =>
      have h : (bump 1 (gaps v)).length = (gaps v).length := by
        cases gaps v <;> rfl
      simp [gaps, h, List.count_cons, ih]

theorem gaps_sum (v : Word) : (gaps v).sum = v.count false := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b with
    | true => simp [gaps, List.count_cons, ih]
    | false =>
      have hn := gaps_ne_nil v
      cases he : gaps v with
      | nil => contradiction
      | cons a xs =>
        rw [he] at ih
        simp only [List.sum_cons] at ih
        simp [gaps, he, bump, List.count_cons]
        omega

theorem gaps_size (v : Word) : v.length + 1 = (gaps v).length + (gaps v).sum := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [gaps_length, gaps_sum] at ih ⊢
    cases b <;> simp [List.count_cons] <;> omega

/-- Cost of changing one gap by `d` letters. -/
def charge (d : Nat) := if d = 0 then 0 else 1

inductive Raise : Nat → Nat → List Nat → List Nat → Prop
  | nil : Raise 0 0 [] []
  | cons {n t xs ys} (a d : Nat) (rest : Raise n t xs ys) :
      Raise (d+n) (charge d+t) (a :: xs) ((a+d) :: ys)

variable {n m k t s : Nat} {xs ys : List Nat} {u v w : Word}

theorem Raise.refl (xs : List Nat) : Raise 0 0 xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons a 0 ih

theorem Raise.length (h : Raise n t xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem Raise.total (h : Raise n t xs ys) : ys.sum = xs.sum + n := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.sum_cons]; omega

theorem Raise.unique (h : Raise n t xs ys) (g : Raise m s xs ys) : t = s := by
  generalize he : ys = zs at g
  induction h generalizing m s zs with
  | nil => cases g; rfl
  | cons a d rest ih =>
    cases g with
    | cons _ e h' =>
      obtain ⟨hl, hr⟩ := List.cons.inj he
      have : d = e := by omega
      rw [this]
      first | rw [ih _ hr h'] | rw [ih _ h' hr]

theorem Raise.bounds (h : Raise n t xs ys) :
    t ≤ n ∧ t ≤ xs.length ∧ (0 < n → 0 < t) := by
  induction h with
  | nil => simp
  | cons a d rest ih =>
    simp only [List.length_cons, charge]
    split <;> omega

theorem Raise.bumpBoth (d : Nat) (h : Raise n t xs ys) :
    Raise n t (bump d xs) (bump d ys) := by
  cases h with
  | nil => exact .nil
  | cons a e rest =>
    simp only [bump]
    rw [Nat.add_right_comm a e d]
    exact .cons (a+d) e rest

theorem Raise.prefixBoth (p : Word) (h : Raise n t (gaps v) (gaps w)) :
    Raise n t (gaps (p ++ v)) (gaps (p ++ w)) := by
  induction p with
  | nil => exact h
  | cons b p ih =>
    cases b with
    | false => exact ih.bumpBoth 1
    | true => simpa [charge, gaps] using Raise.cons 0 0 ih

theorem Raise.bumpOutput (d : Nat) (h : Raise n t xs ys) (hn : xs ≠ []) :
    ∃ r, r ≤ t+1 ∧ Raise (d+n) r xs (bump d ys) := by
  cases h with
  | nil => contradiction
  | @cons n t xs ys a e h' =>
    refine ⟨charge (e+d) + t, ?_, ?_⟩
    · simp only [charge]; split <;> split <;> omega
    · simp only [bump]
      rw [Nat.add_assoc a e d, ← Nat.add_assoc d e n, Nat.add_comm d e]
      exact .cons a (e+d) h'

private theorem split_zeros {x y : Word} (h : x ++ y = zeros n) :
    x = zeros x.length ∧ y = zeros y.length ∧ x.length + y.length = n := by
  obtain ⟨hl, hm⟩ := List.eq_replicate_iff.mp h
  refine ⟨List.eq_replicate_iff.mpr ⟨rfl, ?_⟩, List.eq_replicate_iff.mpr ⟨rfl, ?_⟩,
    by simpa using hl⟩
  · exact fun a ha => hm a (List.mem_append.mpr (.inl ha))
  · exact fun a ha => hm a (List.mem_append.mpr (.inr ha))

/-- Each slot adds zeros to at most one gap, even if it is empty or
shares a gap with another slot. -/
theorem Insert.gapCost (h : Insert k u v w) (hu : u = zeros n) :
    ∃ t, t ≤ k ∧ Raise n t (gaps v) (gaps w) := by
  induction h generalizing n with
  | zero v =>
    have hz : n = 0 := by simpa [zeros] using congrArg List.length hu.symm
    subst n
    exact ⟨0, Nat.le_refl _, .refl _⟩
  | @step k u v w x y rest ih =>
    obtain ⟨hy, hu', hl⟩ := split_zeros hu
    obtain ⟨t, ht, h⟩ := ih hu'
    obtain ⟨r, hr, h'⟩ := h.bumpOutput y.length (gaps_ne_nil v)
    rw [← gaps_zeros] at h'
    rw [← hl, hy]
    simp only [zeros, List.length_replicate]
    exact ⟨r, by omega, h'.prefixBoth x⟩

private theorem prefixExtra (d : Nat) (h : Insert t (zeros n) v w) :
    Insert (charge d+t) (zeros (d+n)) v (zeros d ++ w) := by
  cases d with
  | zero => simpa [charge, zeros] using h
  | succ d =>
    have g := Insert.step [] (zeros (d+1)) h
    simpa [charge, zeros, List.replicate_append_replicate, Nat.add_comm 1 t] using g

/-- Conversely, each changed gap can receive its full increment in one slot. -/
theorem Raise.realize (h : Raise n t xs ys) :
    Insert t (zeros n) (render xs) (render ys) := by
  induction h with
  | nil => exact .zero _
  | @cons n t xs ys a d h ih =>
    have aux : Insert t (zeros n) (following xs) (following ys) := by
      cases h with
      | nil => exact ih
      | cons => exact ih.prefixBase [true]
    have g := prefixExtra d (aux.prefixBase (zeros a))
    have hz : zeros d ++ zeros a = zeros (d+a) := List.replicate_append_replicate
    rw [← List.append_assoc, hz, Nat.add_comm d a] at g
    exact g

theorem Raise.insert (h : Raise n t (gaps v) (gaps w)) : Insert t (zeros n) v w := by
  simpa only [render_gaps] using h.realize

theorem Raise.exact (h : Raise n t (gaps v) (gaps w)) (ht : 0 < t) :
    Exact (Single (zeros n)) (Single v) w t := by
  refine ⟨ht, single_stage.mpr h.insert, ?_⟩
  intro j _ hj
  obtain ⟨s, hs, hs'⟩ := (single_stage.mp hj).gapCost rfl
  exact h.unique hs' ▸ hs

end DegreeSpectrum
