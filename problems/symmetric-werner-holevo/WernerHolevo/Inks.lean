import WernerHolevo.Glue

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! Each used slot carries a frequency and a layer phase, in sixteenth turns.
The second component is kept as a natural number to streamline products. -/

structure Mark where
  freq : ℕ
  angle : ℕ
  deriving DecidableEq

def phase (a : ℕ) := root 16 ^ a
theorem phase_unit (a : ℕ) : UnitPhase (phase a) := (unitRoot (by decide : 16 ≠ 0)).pow _

theorem phase_add (a b : ℕ) : phase (a+b) = phase a * phase b := pow_add _ _ _

theorem phase_mod (a : ℕ) : phase (a%16) = phase a := by
  conv => rhs; rw [← Nat.mod_add_div a 16]
  rw [phase_add]
  unfold phase
  rw [pow_mul, (primitive (by decide : 16 ≠ 0)).pow_eq_one,
    one_pow, mul_one]

theorem phase_half : phase 8 = -1 := by
  have hp := primitive (by decide : 16 ≠ 0)
  have he : phase 8 ≠ 1 := fun h =>
    (by decide : ¬16 ∣ 8) ((hp.pow_eq_one_iff_dvd 8).mp h)
  have h : phase 8 ^ 2 = 1 := by
    rw [phase, ← pow_mul]
    exact hp.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left he

def layer (t : Bool) (a : ℕ) := if t then phase a else (1 : ℂ)
theorem layer_unit (t a) : UnitPhase (layer t a) := by
  cases t
  · simp [layer, UnitPhase]
  exact phase_unit a

theorem layer_add (t a b) : layer t (a+b) = layer t a * layer t b := by
  cases t <;> simp [layer, phase_add]

def Mark.tint (m : Mark) (u : ℂ) : Slot := ⟨m.freq,fun t => u * layer t m.angle⟩

theorem Mark.tint_live (m : Mark) {u : ℂ} (h : u ≠ 0) : (m.tint u).live := by
  exact ⟨false,mul_ne_zero h (layer_unit _ _).ne⟩

@[simp] theorem Mark.tint_freq (m : Mark) (u : ℂ) : (m.tint u).freq = m.freq := rfl

theorem Mark.tint_weight (m : Mark) (u : ℂ) :
    2 * (m.tint u).inner (m.tint u) = 4 * (u * conj u) := by
  simp only [Slot.inner, tint, Fintype.sum_bool, map_mul]
  have h (t) := layer_unit t m.angle
  unfold UnitPhase at h
  rw [mul_mul_mul_comm u _ (conj u), h, mul_mul_mul_comm u _ (conj u), h]
  ring

def Mark.opposite (m n : Mark) : Prop := m.angle%16 = (n.angle + 8)%16
instance (m n : Mark) : Decidable (m.opposite n) := inferInstanceAs
  (Decidable (m.angle%16 = (n.angle + 8)%16))

theorem Mark.opposite.symm {m n : Mark} (h : m.opposite n) : n.opposite m := by
  unfold Mark.opposite at *
  omega

theorem Mark.tint_orth {m n : Mark} (h : m.opposite n) (u v : ℂ) :
    (m.tint u).inner (n.tint v) = 0 := by
  have ht : phase m.angle = phase n.angle * (-1) := by
    rw [← phase_mod m.angle, show m.angle%16 = (n.angle+8)%16 from h, phase_mod,
      phase_add, phase_half]
  have hn := phase_unit n.angle
  unfold UnitPhase at hn
  simp only [Slot.inner, tint, Fintype.sum_bool, layer, ↓reduceIte, ht, map_mul,
    map_one, Bool.false_eq_true]
  linear_combination -u*conj v * hn

/-- An injective allocation of the edge types to two-dimensional Fourier cells. -/
structure Allocation {A : Type} (mark : A → Mark) (n : ℕ) : Prop where
  bound : ∀ a, (mark a).freq < n
  apart : ∀ a b, a ≠ b → (mark a).freq = (mark b).freq → (mark a).opposite (mark b)

def Allocation.check {A : Type} (mark : A → Mark) (n : ℕ) :=
  (∀ a, (mark a).freq < n) ∧
   ∀ a b, a ≠ b → (mark a).freq = (mark b).freq → (mark a).opposite (mark b)

theorem Allocation.of_check {A : Type} {mark : A → Mark} {n}
    (h : check mark n) : Allocation mark n := ⟨h.1,h.2⟩

end WernerHolevo
