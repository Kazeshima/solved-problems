import Rhombus.Fixed

/-!
# Burnside's lemma and the closed formulas

We count the actual quotient of the finite set of admissible tuples.  The
square has four extra symmetries, each fixing exactly `n - 1` tuples.
-/

namespace Rhombus
open Finset DihedralGroup MulAction

private theorem fixed_count {n k d : ℕ} [MulAction (DihedralGroup d) (Core n k)]
    (g : DihedralGroup d) (f : Quad → Quad)
    (hf : ∀ p : Core n k, (g • p).val = f p.val) :
    Nat.card (fixedBy (Core n k) g) = (fixed n k f).card := by
  let e : (fixedBy (Core n k) g) ≃ { p // p ∈ fixed n k f } := {
    toFun := fun p => ⟨p.val.val, mem_filter.mpr ⟨p.val.property, by
      rw [← hf p.val]
      exact congrArg Subtype.val (show g • p.val = p.val from p.property)⟩⟩
    invFun := fun p => ⟨⟨p.val, (mem_filter.mp p.property).1⟩, by
      change g • (⟨p.val, _⟩ : Core n k) = _
      apply Subtype.ext
      rw [hf]
      exact (mem_filter.mp p.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem burnside {n k d : ℕ} [NeZero d] [MulAction (DihedralGroup d) (Core n k)]
    (f : DihedralGroup d → Quad → Quad)
    (hf : ∀ (g : DihedralGroup d) (p : Core n k), (g • p).val = f g p.val) :
    (∑ g, (fixed n k (f g)).card) =
      Nat.card (Quotient (orbitRel (DihedralGroup d) (Core n k))) * (2*d) := by
  classical
  letI : Fintype (Quotient (orbitRel (DihedralGroup d) (Core n k))) := Fintype.ofFinite _
  letI (g : DihedralGroup d) : Fintype (fixedBy (Core n k) g) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup d) (Core n k)
  simp only [← Nat.card_eq_fintype_card, DihedralGroup.nat_card] at h
  rw [← h]
  exact sum_congr rfl fun g _ => (fixed_count g (f g) (hf g)).symm

theorem small_burnside (n k : ℕ) :
    (cores n k).card + (fixed n k (spin 2)).card +
      (fixed n k (rev n)).card + (fixed n k (fun p => rev n (spin 2 p))).card =
      smallCount n k * 4 := by
  have h := burnside (n := n) (k := k) (smallMap n) (fun _ _ => rfl)
  have he : (univ : Finset (DihedralGroup 2)) = {r 0, r 1, sr 0, sr 1} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton] at h
  change (fixed n k (spin 0)).card + ((fixed n k (spin 2)).card +
    ((fixed n k (rev n)).card + (fixed n k (fun p => rev n (spin 2 p))).card)) =
    smallCount n k * 4 at h
  simpa only [fixed_identity, add_assoc] using h

theorem square_burnside (k : ℕ) :
    smallCount (2*k) k * 4 + 4*(2*k-1) = squareCount k * 8 := by
  have h := burnside (n := 2*k) (k := k) (squareMap (2*k)) (fun _ _ => rfl)
  have he : (univ : Finset (DihedralGroup 4)) =
    {r 0, r 2, sr 0, sr 2, r 1, r 3, sr 1, sr 3} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  change (fixed (2*k) k (spin 0)).card + ((fixed (2*k) k (spin 2)).card +
    ((fixed (2*k) k (rev (2*k))).card + ((fixed (2*k) k (fun p => rev (2*k) (spin 2 p))).card +
    ((fixed (2*k) k (spin 1)).card + ((fixed (2*k) k (spin 3)).card +
    ((fixed (2*k) k (fun p => rev (2*k) (spin 1 p))).card +
    (fixed (2*k) k (fun p => rev (2*k) (spin 3 p))).card)))))) =
    squareCount k * 8 at h
  rw [fixed_identity, quarter_turn, three_quarters, first_edge_axis, second_edge_axis] at h
  have hs := small_burnside (2*k) k
  omega

/-- The order-four orbit polynomial before substituting the two floors. -/
def poly (n k p q : ℚ) : ℚ :=
  (labelled n k + (n-1)^2 + p^2 + q^2 - 2 * (tri k + tri (n-k))) / 4

def value (n k : ℕ) : ℚ := poly n k ((n+k)/2 : ℕ) ((2*n-k)/2 : ℕ)

theorem small_count (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (smallCount n k : ℚ) = value n k := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (small_burnside n k)
  push_cast at h
  rw [card_cores n k hk hn, half_turn n k hk hn, horizontal n k hk hn, vertical n k hk hn] at h
  unfold value poly
  linarith

theorem square_count (k : ℕ) (hk : 1 ≤ k) :
    (squareCount k : ℚ) = (value (2*k) k + (2*(k : ℚ)-1)) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (square_burnside k)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*k)] at h
  push_cast at h
  rw [small_count (2*k) k hk le_rfl] at h
  linarith

/-- A233331, including its initial square entry in each column. -/
theorem count_formula (n k : ℕ) (hk : 1 ≤ k) :
    (count n k : ℚ) =
      if n < 2*k then 0 else
        if n = 2*k then (value n k + ((n : ℚ)-1)) / 2 else value n k := by
  unfold count
  split
  · simp
  · split
    · subst n
      simp only [square_count k hk, Nat.cast_mul, Nat.cast_ofNat]
    · exact small_count n k hk (by omega)

theorem after_square (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    (count n k : ℚ) = value n k := by
  rw [count_formula n k hk, if_neg (by omega), if_neg (by omega)]

end Rhombus
