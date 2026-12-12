import WernerHolevo.Quadratic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! Accelerate kernel verification by computing all Jacobian columns in one
    integer. The coarse bound below certifies that digits never interfere. -/
namespace Quad

def radix : ℤ := 2^156
def bias : ℤ := 2^154

def pack (f : ℕ → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f j + radix * pack f (j+1) n

def scan (q : ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (|q % radix - bias| ≤ H) && scan (q/radix) n

/-- Expand each coordinate only once. The fallback also covers systems
    addressing more than n+2 formal coordinates. -/
def row (D : Data) (n k : ℕ) := pack (fun j => D.step j k) 0 n

def cached (D : Data) (n k : ℕ) :=
  ((List.range (n+2)).map (row D n)).getD k (row D n k)

theorem cached_eq (D : Data) (n : ℕ) :
    cached D n = (fun k => pack (fun j => D.step j k) 0 n) := by
  ext k
  rw [cached,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hk : k < n+2
  · rw [List.getElem?_range hk]
    rfl
  rw [List.getElem?_eq_none (by simpa using not_lt.mp hk)]
  rfl

def packed (D : Data) (n i : ℕ) (p : Poly) :=
  pack (fun j => bias + (if i = j then A else 0)) 0 n -
  lin D.point (cached D n) p

def fast (D : Data) (n i : ℕ) (p : Poly) : Bool :=
  decide (p.length ≤ 64) && decide (|eval D.point p| ≤ F) && scan (packed D n i p) n

theorem point_bound (D : Data) (k : ℕ) : |D.point k| ≤ 2^102 := by
  have hm := Nat.mod_lt (D.center >>> (103*k)) (by decide : 0 < 2^103)
  rw [Data.point,abs_le]
  unfold Q
  split_ifs <;> omega

theorem lin_bound (D : Data) (j : ℕ) (p : Poly) :
    |lin D.point (D.step j) p| ≤ (p.length : ℤ) * 2^145 := by
  induction p with
  | nil => simp [lin]
  | cons m p ih =>
    have hp (x y : ℕ) : |D.point x * D.step j y| ≤ (2:ℤ)^144 := by
      rw [abs_mul, show (2:ℤ)^144 = 2^102 * B by norm_num [B]]
      exact mul_le_mul (point_bound D x) (D.step_bound j y) (abs_nonneg _) (by positivity)
    have h := (abs_add_le _ _).trans (add_le_add (hp m.x m.y) (hp m.y m.x))
    rw [lin,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (abs_add_le _ _).trans
    split_ifs
    · rw [abs_neg]; linarith
    linarith

theorem no_carry (D : Data) (i j : ℕ) (p : Poly) (h : p.length ≤ 64) :
    0 ≤ bias + defect D i j p ∧ bias + defect D i j p < radix := by
  have he := abs_le.mp (lin_bound D j p)
  unfold defect A bias radix
  split_ifs <;> omega

theorem lin_rec (x v w : ℕ → ℤ) (p : Poly) :
    lin x (fun k => v k + radix * w k) p = lin x v p + radix * lin x w p := by
  induction p with
  | nil => simp [lin]
  | cons m p ih =>
    simp only [lin, ih]
    split <;> ring

theorem lin_zero (x : ℕ → ℤ) (p : Poly) : lin x (fun _ => 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih => simp [lin, ih]

theorem pack_eq (D : Data) (i : ℕ) (p : Poly) (j n : ℕ) :
    pack (fun a => bias + (if i = a then A else 0)) j n -
    lin D.point (fun k => pack (fun a => D.step a k) j n) p =
    pack (fun a => bias + defect D i a p) j n := by
  induction n generalizing j with
  | zero => simp [pack,lin_zero]
  | succ n ih =>
    simp only [pack,lin_rec,← ih]
    unfold defect
    ring

theorem scan_sound (f : ℕ → ℤ) (hf : ∀ j, 0 ≤ f j ∧ f j < radix)
    (j n : ℕ) (ht : scan (pack f j n) n = true) :
    ∀ a : ℕ, j ≤ a → a < j+n → |f a - bias| ≤ H := by
  induction n generalizing j with
  | zero => intro a ha hb; omega
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hf j
    rw [pack,scan,Bool.and_eq_true,decide_eq_true_eq,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu,
      Int.add_mul_ediv_left _ _ (by norm_num [radix] : radix ≠ 0),
      Int.ediv_eq_zero_of_lt hl hu,zero_add] at ht
    intro a ha hb
    by_cases h : a=j
    · exact h.symm ▸ ht.1
    exact ih (j+1) ht.2 a (by omega) (by omega)

theorem fast_sound {D : Data} {n i : ℕ} {p : Poly} (h : fast D n i p = true) :
    Test D n i p := by
  simp only [fast,packed,Bool.and_eq_true,decide_eq_true_eq,cached_eq,pack_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro j
  have hj := scan_sound (fun a => bias + defect D i a p)
    (fun a => no_carry D i a p h.1.1) 0 n h.2 j.val (Nat.zero_le _) (by simp)
  simpa using hj

/-- The cheaper Boolean predicate implies every integer bound in Test. -/
theorem checked_of_fast {D : Data} {n : ℕ} {sys : Fin n → Poly}
    (h : ∀ i : Fin n, fast D n i.val (sys i) = true) : Checked D sys :=
  fun i => fast_sound (h i)

end Quad

end WernerHolevo
