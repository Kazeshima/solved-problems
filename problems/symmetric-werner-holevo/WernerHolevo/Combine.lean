import WernerHolevo.Fourier

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V I : Type} [Fintype V] [Fintype I] {R : I → Type} [∀ i, Fintype (R i)]

open scoped Classical

namespace Table

variable (T : ∀ i, Table V (R i))

def mult (a b : V) : ℕ := ∑ i, if (T i).covers a b then 1 else 0

def rows (r : Σ i, R i) : Mat V := (T r.1).entry r.2

theorem mult_coeff (a b c d : V) :
    2 * (∑ r, rows T r a b * conj (rows T r c d)) =
      Fintype.card V * (mult T a b : ℂ) * pair a b c d := by
  rw [Fintype.sum_sigma, mul_sum, mult, Nat.cast_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [rows]
  rw [(T i).coeff]
  by_cases h : (T i).covers a b <;> simp [h]

theorem mult_pos (h : ∀ a b, ∃ i, (T i).covers a b) (a b : V) : 1 ≤ mult T a b := by
  obtain ⟨i,hi⟩ := h a b
  unfold mult
  exact le_trans (by simp [hi]) (single_le_sum (f :=
    fun j => if (T j).covers a b then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i))

def size (a b : V) : ℕ := 1 + if a = b then 1 else 0

omit [Fintype V] in
theorem size_cast (a b : V) : (size a b : ℂ) = pair a b a b := by
  rw [pair_self, size]
  by_cases h : a = b <;> norm_num [h]

theorem row_mass (a : V) :
    2 * Fintype.card (Σ i, R i) =
      Fintype.card V * ∑ b, mult T a b * size a b := by
  apply (Nat.cast_inj (R := ℂ)).mp
  push_cast
  rw [mul_sum]
  have hb (b : V) :
      Fintype.card V * ((mult T a b : ℂ) * size a b) =
      2 * (∑ r, rows T r a b * conj (rows T r a b)) := by
    rw [size_cast, mult_coeff, mul_assoc]
  simp_rw [hb]
  rw [← mul_sum, sum_comm]
  have hr (r : Σ i, R i) : ∑ b, rows T r a b * conj (rows T r a b) = 1 := by
    rw [← pick_yes (p := a = a) rfl]
    exact ((T r.1).good r.2).gram a a
  simp [hr]

theorem mult_one (h : ∀ a b, ∃ i, (T i).covers a b)
    (card : 2 * Fintype.card (Σ i, R i) = Fintype.card V * (Fintype.card V + 1))
    (a b : V) : mult T a b = 1 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hr := Nat.eq_of_mul_eq_mul_left hn (card.symm.trans (row_mass T a))
  have hs : ∑ b, size a b = Fintype.card V + 1 := by
    simp [size, sum_add_distrib]
  have hi (x : V) (_ : x ∈ univ) : size a x ≤ mult T a x * size a x :=
    Nat.le_mul_of_pos_left _ (mult_pos T h a x)
  have he := (sum_eq_sum_iff_of_le hi).mp (hs.trans hr) b (mem_univ _)
  have hb : 0 < size a b := by unfold size; omega
  exact Nat.eq_of_mul_eq_mul_right hb (he.symm.trans (one_mul _).symm)

theorem combine (h : ∀ a b, ∃ i, (T i).covers a b)
    (card : 2 * Fintype.card (Σ i, R i) = Fintype.card V * (Fintype.card V + 1)) :
    Optimal V := by
  refine ⟨Σ i, R i, inferInstance, ⟨rows T, fun _ _ => True,
    fun r => (T r.1).good r.2, ?_⟩, fun _ _ => trivial, card⟩
  intro a b c d
  rw [mult_coeff, mult_one T h card]
  simp

end Table

end WernerHolevo
