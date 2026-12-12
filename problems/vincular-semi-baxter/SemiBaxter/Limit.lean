import SemiBaxter.Series

/-!
A coefficientwise fixed-point lemma. Every use of an unknown series on
the right of a recursion must lie behind at least one insertion.
-/

noncomputable section
namespace SemiBaxter

def Agree (n : ℕ) (A B : Op) : Prop := ∀ i, i < n → atDeg i A = atDeg i B

namespace Agree

variable {n : ℕ} {a b c d : Op}

theorem rfl (n : ℕ) (a : Op) : Agree n a a := fun _ _ => Eq.refl _

theorem mul (h : Agree n a b) (g : Agree n c d) : Agree n (a * c) (b * d) := by
  intro i hi
  unfold atDeg
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr (Eq.refl _)
  intro p hp
  have hh : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
  rw [h p.1 (by omega), g p.2 (by omega)]

theorem add (h : Agree n a b) (g : Agree n c d) : Agree n (a + c) (b + d) := by
  intro i hi
  rw [map_add, map_add, h i hi, g i hi]

theorem sub (h : Agree n a b) (g : Agree n c d) : Agree n (a - c) (b - d) := by
  intro i hi
  rw [map_sub, map_sub, h i hi, g i hi]

theorem pow (h : Agree n a b) (m : ℕ) : Agree n (a ^ m) (b ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact rfl _ _
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem cols {u v : ℕ → Op} (h : ∀ i, Agree n (u i) (v i)) :
    Agree n (columns u) (columns v) := by
  intro k hk
  apply end_ext
  intro i
  rw [at_columns, at_columns, h i k hk]

theorem later (h : Agree n a b) : Agree (n + 1) (t * a) (t * b) := by
  intro i hi
  cases i with
  | zero => rw [at_zero_t, at_zero_t]
  | succ i => rw [at_succ_t, at_succ_t, h i (by omega)]

theorem eq (h : ∀ m, Agree m a b) : a = b :=
  PowerSeries.ext fun i => h (i + 1) i (Nat.lt_succ_self _)

end Agree

def Approximation (F : Op → Op) : ℕ → Op
  | 0 => 0
  | n + 1 => F (Approximation F n)

def limitOf (F : Op → Op) : Op :=
  PowerSeries.mk fun i => atDeg i (Approximation F (i + 1))

theorem limitOf_eq (F : Op → Op)
    (h : ∀ {n a b}, Agree n a b → Agree (n + 1) (F a) (F b)) :
    limitOf F = F (limitOf F) := by
  have chain : ∀ n k, n ≤ k → Agree n (Approximation F k) (Approximation F n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)
    | succ n ih =>
      rintro (_|k) hk
      · omega
      exact h (ih k (by omega))
  apply PowerSeries.ext
  intro i
  have ha : Agree i (Approximation F i) (limitOf F) := by
    intro k hk
    unfold limitOf atDeg
    rw [PowerSeries.coeff_mk]
    exact chain (k + 1) i hk k (Nat.lt_succ_self _)
  unfold limitOf atDeg
  rw [PowerSeries.coeff_mk]
  exact h ha i (Nat.lt_succ_self i)

theorem no_constant_loop (A B : Op) (h : A = t * (B * A)) : A = 0 := by
  apply Agree.eq
  intro n
  induction n with
  | zero => exact fun _ hk => False.elim (Nat.not_lt_zero _ hk)
  | succ n ih =>
    have g := ((Agree.rfl n B).mul ih).later
    rw [mul_zero, mul_zero, ← h] at g
    exact g

end SemiBaxter
