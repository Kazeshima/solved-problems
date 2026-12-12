import Transversal.Construction

namespace Transversal

structure Certificate where
  modulus : ℕ
  masks : List ℕ
  weights : List ℕ
  phases : ℕ
  angles : List ℕ

namespace Certificate

variable (c : Certificate)

def words (n : ℕ) (i : Fin (n+1)) : Word n :=
  fun j => (c.masks.getD i.val 0).testBit j.val

def weight (n : ℕ) (i : Fin (n+1)) : ℕ := c.weights.getD i.val 0

def phase (n : ℕ) (i : Fin (n+1)) : Bool := c.phases.testBit i.val

def angle (n : ℕ) (j : Fin n) : ℕ := c.angles.getD j.val 0

def Good (n : ℕ) : Prop :=
  Valid c.modulus (c.words n) (c.weight n) (c.phase n) (c.angle n)

theorem realize {n m : ℕ} (h : c.Good n) (hd : m ∣ c.modulus) : Realized n m :=
  Valid.realized h hd

end Certificate

/-- The asserted spectra for block sizes 7, 8 and 9. -/
def Spectrum (n m : ℕ) : Prop :=
  0 < m ∧ ((n = 7 ∧ m ≤ 18) ∨ (n = 8 ∧ (m ≤ 40 ∨ m = 42)) ∨
    (n = 9 ∧ (m ≤ 98 ∨ (100 ≤ m ∧ m ≤ 102) ∨ m ∈ [104,105,108,110])))

instance (n m : ℕ) : Decidable (Spectrum n m) := by
  unfold Spectrum
  infer_instance

theorem certificate_cover {n m : ℕ} (catalogue : List Certificate)
    (accepted : ∀ c ∈ catalogue, c.Good n)
    (covered : catalogue.any (fun c => decide (m ∣ c.modulus)) = true) :
    Realized n m := by
  obtain ⟨c, hc, hdiv⟩ := List.any_eq_true.mp covered
  exact c.realize (accepted c hc) (of_decide_eq_true hdiv)

end Transversal
