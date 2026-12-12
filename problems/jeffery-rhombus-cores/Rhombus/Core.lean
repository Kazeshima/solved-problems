import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-!
# Jeffery's core model

The four indices are ordered counterclockwise, starting at the rightmost vertex
of the central rhombus.  We group consecutive pairs only to use Cartesian products.
-/
namespace Rhombus

open Finset

abbrev Pair := ℕ × ℕ
abbrev Quad := Pair × Pair

/-- Two positive indices, each at most `m`. -/
def box (m : ℕ) : Finset Pair := Icc 1 m ×ˢ Icc 1 m

@[simp] theorem mem_box {m a b : ℕ} :
    (a, b) ∈ box m ↔ (1 ≤ a ∧ a ≤ m) ∧ (1 ≤ b ∧ b ≤ m) := by
  simp [box]

@[simp] theorem card_box (m : ℕ) : (box m).card = m ^ 2 := by
  simp [box, Nat.card_Icc, sq]

/-- Index pairs surviving one corner test. -/
def band (n j : ℕ) : Finset Pair :=
  (box (n - 1)).filter fun p => p.2 ≤ p.1 + j

/-- Index pairs counted for one of the two diagonal reflections. -/
def cut (m j : ℕ) : Finset Pair :=
  (box m).filter fun p => j ≤ p.1 + p.2

@[simp] theorem mem_band {n j a b : ℕ} :
    (a, b) ∈ band n j ↔ ((1 ≤ a ∧ a ≤ n - 1) ∧ (1 ≤ b ∧ b ≤ n - 1)) ∧ b ≤ a + j := by
  simp [band]

@[simp] theorem mem_cut {m j a b : ℕ} :
    (a, b) ∈ cut m j ↔ ((1 ≤ a ∧ a ≤ m) ∧ (1 ≤ b ∧ b ≤ m)) ∧ j ≤ a + b := by
  simp [cut]

/-- The excluded triangular corner has side parameter `j`. -/
def tri (j : ℚ) : ℚ := (j - 1) * (j - 2) / 2

def ordered (m : ℕ) : Finset Pair := (box m).filter fun p => p.1 < p.2

@[simp] theorem mem_ordered {m a b : ℕ} :
    (a, b) ∈ ordered m ↔ ((1 ≤ a ∧ a ≤ m) ∧ (1 ≤ b ∧ b ≤ m)) ∧ a < b := by
  simp [ordered]

private theorem card_ordered (j : ℕ) (hj : 1 ≤ j) :
    ((ordered (j - 1)).card : ℚ) = tri j := by
  let m := j - 1
  let below := (box m).filter fun p => p.2 < p.1
  have hc : below.card = (ordered m).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp [below] at h ⊢
      omega
    · rintro ⟨a, b⟩ h
      simp [below] at h ⊢
      omega
    · intros; rfl
    · intros; rfl
  have hu : ordered m ∪ below = (Icc 1 m).offDiag := by
    ext ⟨a,b⟩
    simp [below]
    omega
  have hd : Disjoint (ordered m) below := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h h'
    simp [below] at h h'
    omega
  have ht := card_union_of_disjoint hd
  rw [hc, hu, offDiag_card] at ht
  have he : (Icc 1 m).card = m := by simp [Nat.card_Icc]
  rw [he] at ht
  have hle : m ≤ m * m := by nlinarith
  have h : (m : ℚ) * m - m = (ordered m).card + ((ordered m).card : ℚ) := by
    simpa [Nat.cast_sub hle] using congrArg (Nat.cast : ℕ → ℚ) ht
  change ((ordered m).card : ℚ) = _
  have hm : (m : ℚ) = (j : ℚ) - 1 := by simp [m, Nat.cast_sub hj]
  rw [hm] at h
  unfold tri
  linarith

theorem card_cut (m j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m + 2) :
    ((cut m j).card : ℚ) = (m : ℚ)^2 - tri j := by
  let bad := (box m).filter fun p => ¬ j ≤ p.1 + p.2
  have hb : bad.card = (ordered (j - 1)).card := by
    refine card_bij' (fun p _ => (p.1, j - p.2)) (fun p _ => (p.1, j - p.2)) ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨a,b⟩ h
      simp [bad] at h ⊢
      omega
  have ht : (cut m j).card + bad.card = (box m).card :=
    filter_card_add_filter_neg_card_eq_card (fun p : Pair => j ≤ p.1 + p.2)
  rw [hb, card_box] at ht
  rw [← card_ordered j hj, eq_sub_iff_add_eq]
  exact_mod_cast ht

theorem card_band (n j : ℕ) (hj : j < n) :
    ((band n j).card : ℚ) = ((n : ℚ) - 1)^2 - tri ((n : ℚ) - j) := by
  let bad := (box (n - 1)).filter fun p => ¬ p.2 ≤ p.1 + j
  have hb : bad.card = (ordered (n - j - 1)).card := by
    refine card_bij' (fun p _ => (p.1, p.2 - j)) (fun p _ => (p.1, p.2 + j)) ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨a,b⟩ h
      simp [bad] at h ⊢ <;> omega
  have ht : (band n j).card + bad.card = (box (n - 1)).card :=
    filter_card_add_filter_neg_card_eq_card (fun p : Pair => p.2 ≤ p.1 + j)
  rw [hb, card_box] at ht
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (by omega : 1 ≤ n),
    ← Nat.cast_sub hj.le, ← card_ordered (n - j) (by omega), eq_sub_iff_add_eq]
  exact_mod_cast ht

/-- The non-overlap test in §2, pp. 3–4 of L. E. Jeffery's note on A233332. -/
def cores (n k : ℕ) : Finset Quad :=
  ((box (n - 1)) ×ˢ (box (n - 1))).filter fun p =>
    p.1.1 ≤ p.2.2 + k ∧ p.1.2 ≤ p.1.1 + (n - k) ∧
    p.2.1 ≤ p.1.2 + k ∧ p.2.2 ≤ p.2.1 + (n - k)

@[simp] theorem mem_cores {n k a b c d : ℕ} :
    ((a,b),(c,d)) ∈ cores n k ↔
      (1 ≤ a ∧ a < n) ∧ (1 ≤ b ∧ b < n) ∧ (1 ≤ c ∧ c < n) ∧ (1 ≤ d ∧ d < n) ∧
      a ≤ d + k ∧ b ≤ a + (n - k) ∧ c ≤ b + k ∧ d ≤ c + (n - k) := by
  simp [cores]
  omega

/-- The unreduced count, extended polynomially in both variables. -/
def labelled (n k : ℚ) : ℚ :=
  ((n - 1)^2 - tri k)^2 + ((n - 1)^2 - tri (n - k))^2 - (n - 1)^4

/-- The two pairs of opposite inequalities cannot both suffer a violation.
Their union is the full box and their intersection consists of the cores. -/
theorem card_cores (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((cores n k).card : ℚ) = labelled n k := by
  let S := band n (n-k) ×ˢ band n (n-k)
  let T := ((box (n-1)) ×ˢ (box (n-1))).filter fun p =>
    p.1.1 ≤ p.2.2 + k ∧ p.2.1 ≤ p.1.2 + k
  have hc : T.card = (band n k ×ˢ band n k).card := by
    refine card_bij' (fun p _ => ((p.1.2,p.2.1),(p.2.2,p.1.1)))
      (fun p _ => ((p.2.2,p.1.1),(p.1.2,p.2.1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [T] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [T] at h ⊢
      omega
    · intros; rfl
    · intros; rfl
  have hu : S ∪ T = (box (n-1)) ×ˢ (box (n-1)) := by
    ext ⟨⟨a,b⟩,c,d⟩
    simp [S, T]
    omega
  have hi : S ∩ T = cores n k := by
    ext ⟨⟨a,b⟩,c,d⟩
    simp [S, T]
    omega
  have ht := card_union_add_card_inter S T
  rw [hu, hi, hc] at ht
  dsimp only [S] at ht
  simp only [card_product, card_box] at ht
  have h := congrArg (Nat.cast : ℕ → ℚ) ht
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, card_band n (n-k) (by omega), card_band n k (by omega),
    Nat.cast_sub (by omega : k ≤ n), sub_sub_cancel] at h
  unfold labelled
  linarith

end Rhombus
