import WernerHolevo.Core

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V : Type} [Fintype V] {n : ℕ} {u z : ℂ}

theorem UnitPhase.mul (hu : UnitPhase u) (hz : UnitPhase z) : UnitPhase (u*z) := by
  unfold UnitPhase at *
  rw [map_mul, mul_mul_mul_comm u z _ _, hu, hz, one_mul]

theorem UnitPhase.pow (hz : UnitPhase z) (m : ℕ) : UnitPhase (z^m) := by
  unfold UnitPhase at *
  rw [map_pow, ← mul_pow, hz, one_pow]

theorem UnitPhase.ne (hz : UnitPhase z) : z ≠ 0 := by
  intro h
  simp [UnitPhase,h] at hz

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitive (hn : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem unitRoot (hn : n ≠ 0) : UnitPhase (root n) := by
  rw [UnitPhase, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    (primitive hn).norm'_eq_one hn, one_pow, Complex.ofReal_one]

theorem harmonic {i j : ℕ} (hi : i < n) (hj : j < n) :
    (∑ k : Fin n, ((root n)^k.val)^i * conj (((root n)^k.val)^j)) =
    (n : ℂ) * pick (i = j) := by
  have hn : n ≠ 0 := by omega
  have h := primitive hn
  by_cases e : i = j
  · subst j
    rw [pick_yes rfl, mul_one]
    convert Finset.sum_const (s := (univ : Finset (Fin n))) (1 : ℂ) using 1
    · exact sum_congr rfl fun k _ => ((unitRoot hn).pow k.val).pow i
    · simp
  rw [pick_no e, mul_zero]
  let w := root n ^ i * conj (root n ^ j)
  have he : w ≠ 1 := by
    intro ht
    apply e
    apply h.pow_inj hi hj
    have hu := (unitRoot hn).pow j
    calc
      _ = root n ^ i * (conj (root n ^ j) * root n ^ j) := by
        rw [mul_comm (conj _), show root n ^ j * conj (root n ^ j) = 1 from hu, mul_one]
      _ = _ := by rw [← mul_assoc, show root n ^ i * conj (root n ^ j) = 1 from ht, one_mul]
  have hw : w ^ n = 1 := by
    dsimp [w]
    rw [mul_pow, ← map_pow, pow_right_comm _ i, pow_right_comm _ j, h.pow_eq_one]
    simp
  calc
    _ = ∑ k : Fin n, w ^ k.val := by
      refine sum_congr rfl fun k _ => ?_
      dsimp [w]
      rw [mul_pow, ← map_pow, pow_right_comm _ i, pow_right_comm _ j]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun l => w ^ l), geom_sum_eq he, hw, sub_self, zero_div]

theorem slot_sum {s u : Slot} (hs : s.freq < n) (hu : u.freq < n) :
    (∑ r : Bool × Fin n, s.atPhase r.1 (root n ^ r.2.val) *
      conj (u.atPhase r.1 (root n ^ r.2.val))) =
    s.inner u * (n * pick (s.freq = u.freq)) := by
  rw [Fintype.sum_prod_type, Slot.inner, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [← harmonic hs hu, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Slot.atPhase, map_mul]
  ring

theorem Valid.equal_weight {P : Chart V} (h : Valid P n) {a b c d : V}
    (la : (P a b).live) (lc : (P c d).live) :
    2 * (P a b).inner (P c d) * pick ((P a b).freq = (P c d).freq) = pair a b c d := by
  by_cases he : Same a b c d
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [pick_yes rfl, mul_one, h.weight a b la, pair_self]
    · rw [h.symm b a, pick_yes rfl, mul_one, h.weight a b la, pair_swap, pair_self]
  rw [pair_zero he]
  by_cases eq : (P a b).freq = (P c d).freq
  · rw [h.orth a b c d la lc eq he, mul_zero, zero_mul]
  rw [pick_no eq, mul_zero]

def Packet.table (P : Packet V) (hne : Fintype.card V ≠ 0) :
    Table V (Bool × Fin (Fintype.card V)) where
  entry r a b := (P.chart a b).atPhase r.1 ((root (Fintype.card V))^r.2.val)
  covers := P.covers
  good r := ⟨fun a b => by rw [P.valid.symm a b],
    P.valid.gram r.1 _ ((unitRoot hne).pow _)⟩
  coeff a b c d := by
    by_cases ha : (P.chart a b).live
    · by_cases hc : (P.chart c d).live
      · rw [slot_sum (P.valid.bound a b ha) (P.valid.bound c d hc),
          pick_yes (show P.covers a b from ha), ← P.valid.equal_weight ha hc]
        ring
      have hh : ¬ Same a b c d := by
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact hc ha
        · rw [P.valid.symm a b] at ha
          exact hc ha
      simp [Slot.atPhase, Slot.dead hc, pair_zero hh]
    simp [Slot.atPhase, Slot.dead ha, Packet.covers, pick_no ha]

end WernerHolevo
