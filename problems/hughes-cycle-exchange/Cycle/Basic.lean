import Std

/-!
# Paths with two exterior tags

Tags occupy positions 1 through n. Positions 0 and n+1 are fixed exterior tags.
A turn at cut i means that tags i and i+1 differ.
-/

namespace Hughes.Cycle



abbrev Path := Nat → Bool

def bit (a : Bool) : Nat := if a then 1 else 0

def step (h : Path) (i : Nat) : Bool := h i != h (i+1)

def mass (h : Path) (e : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => mass h e i + bit (h (i+1) == e)

def cost (h : Path) : Nat → Nat
  | 0 => 0
  | i+1 => cost h i + bit (step h i)

def turns (n : Nat) (h : Path) : Nat := cost h (n+1)

def Ends (n : Nat) (h p : Path) : Prop := h 0 = p 0 ∧ h (n+1) = p (n+1)

def Balanced (n : Nat) (h p : Path) : Prop := mass h true n = mass p true n

structure Fits (n : Nat) (E : Nat → Prop) (h p : Path) : Prop where
  ends : Ends n h p
  fixed : ∀ i, i ≤ n → ¬ E i → step h i = step p i

def Least (n : Nat) (E : Nat → Prop) (h : Path) : Prop :=
  ∀ p : Path, Fits n E h p → Balanced n h p → turns n h ≤ turns n p

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl

theorem bit_le (a : Bool) : bit a ≤ 1 := by cases a <;> decide

theorem bit_not (a : Bool) : bit (!a) + bit a = 1 := by cases a <;> decide

theorem same_or_not (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

theorem flip_step (a b : Bool) : ((!a) != (!b)) = (a != b) := by
  cases a <;> cases b <;> decide

theorem step_off : step h i = false ↔ h i = h (i+1) := by simp [step]

theorem step_on : step h i = true ↔ h i ≠ h (i+1) := by simp [step]

theorem bit_of_turn (h' : step h i = true) : bit (step h i) = 1 := by rw [h']; rfl

theorem step_congr (hi : h i = p i) (hj : h (i+1) = p (i+1)) :
    step h i = step p i := by simp only [step, hi, hj]

theorem mass_pair (h : Path) (e : Bool) (n : Nat) :
    mass h e n + mass h (!e) n = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [mass]
    have aux : bit (h (i+1) == e) + bit (h (i+1) == (!e)) = 1 := by
      cases h (i+1) <;> cases e <;> decide
    omega

theorem mass_le (h : Path) (e : Bool) (n : Nat) : mass h e n ≤ n := by
  have := mass_pair h e n
  omega

@[elab_as_elim] theorem from_le {P : Nat → Prop} (hij : i ≤ j) (base : P i)
    (succ : ∀ t, i ≤ t → t < j → P t → P (t+1)) : P j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    exact this ▸ base
  | succ j ih =>
    by_cases h : i = j+1
    · exact h ▸ base
    exact succ j (by omega) (by omega)
      (ih (by omega) (fun t it tj => succ t it (by omega)))

theorem mass_mono (h : Path) (e : Bool) (hij : i ≤ j) :
    mass h e i ≤ mass h e j := by
  refine from_le hij (Nat.le_refl _) ?_
  intro j _ _ ih
  rw [mass]
  omega

theorem mass_bounds (h : Path) (e : Bool) (hij : i ≤ j) :
    mass h e j + i ≤ mass h e i + j := by
  have := mass_pair h e i
  have := mass_pair h e j
  have := mass_mono h (!e) hij
  omega

theorem Balanced.at_side (hh : Balanced n h p) (e : Bool) :
    mass h e n = mass p e n := by
  cases e
  · have := mass_pair h true n
    have := mass_pair p true n
    simp only [Bool.not_true] at *
    unfold Balanced at hh
    omega
  · exact hh

theorem balanced_of_mass (he : mass h e n = mass p e n) : Balanced n h p := by
  cases e
  · have := mass_pair h false n
    have := mass_pair p false n
    simp only [Bool.not_false] at *
    unfold Balanced
    omega
  · exact he

theorem Fits.refl (h : Path) : Fits n E h h := ⟨⟨rfl,rfl⟩, fun _ _ _ => rfl⟩

theorem Fits.symm (hh : Fits n E h p) : Fits n E p h :=
  ⟨⟨hh.ends.1.symm,hh.ends.2.symm⟩, fun i hi e => (hh.fixed i hi e).symm⟩

theorem Fits.trans (hh : Fits n E h p) (hp : Fits n E p q) : Fits n E h q :=
  ⟨⟨hh.ends.1.trans hp.ends.1, hh.ends.2.trans hp.ends.2⟩,
    fun i hi e => (hh.fixed i hi e).trans (hp.fixed i hi e)⟩

theorem Least.transport (hh : Least n E h) (hf : Fits n E h p)
    (hb : Balanced n h p) (hc : turns n p ≤ turns n h) : Least n E p := by
  intro q hq bq
  exact Nat.le_trans hc (hh q (hf.trans hq) (Eq.trans hb bq))

theorem cost_parity (h : Path) (n : Nat) :
    cost h n % 2 = bit (h 0 != h n) := by
  induction n with
  | zero => simp [cost]
  | succ i ih =>
    rw [cost, Nat.add_mod, ih]
    unfold step
    cases h 0 <;> cases h i <;> cases h (i+1) <;> decide

theorem Ends.parity (hh : Ends n h p) : turns n h % 2 = turns n p % 2 := by
  simp only [turns, cost_parity, hh.1, hh.2]

theorem Ends.improve (hh : Ends n h p) (hc : turns n h < turns n p) :
    turns n h + 2 ≤ turns n p := by
  have := hh.parity
  omega

end Hughes.Cycle
