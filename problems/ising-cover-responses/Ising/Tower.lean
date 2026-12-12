import Ising.Root

/-! Composition in the high-field normalization. -/
noncomputable section
namespace Ising
open Finset

/-- A chain of actual two-lift steps with matching intermediate
partition series. The chain need not have compatible labellings. -/
inductive Tower : S → S → ℕ → Prop
  | start (p : S) (h : ct p = 1) : Tower p p 1
  | extend {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
      {p : S} {m : ℕ} (G : Data V A) (F : Finset A) (t : A → Bool)
      (prev : Tower p (G.Z F) m) :
      Tower p ((G.lift t).Z (Data.both F)) (m*2)

theorem Data.LT'_difference {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (G : Data V A) (t : A → Bool) (F : Finset A) (k : ℕ) :
    Good k (G.Z F ^ 2 * ((G.lift t).Z (Data.both F))⁻¹ - 1) := by
  rw [G.quotient_expansion t F, add_sub_cancel_left]
  exact Good.sum _ fun D _ => G.defectRatio_good t F D k

theorem Good.unital {p q : S} {k : ℕ} (hp : Good k (p - 1)) (hq : Good k (q - 1)) :
    Good k (p*q - 1) := by
  convert ((hp.mul hq).add hp).add hq using 1
  ring

theorem Tower.LT' {p q : S} {m : ℕ} (h : Tower p q m) (k : ℕ) :
    Good k (p^m * q⁻¹ - 1) := by
  induction h with
  | start p hp =>
    have hne : PowerSeries.constantCoeff ℝ p ≠ 0 := by
      change ct p ≠ 0
      rw [hp]
      exact one_ne_zero
    rw [pow_one,PowerSeries.mul_inv_cancel _ hne,sub_self]
    exact Good.zero
  | @extend V A _ _ _ p m G F t _ ih =>
    have he := (ih.unital ih).unital (G.LT'_difference t F k)
    rw [pow_mul]
    convert he using 1
    rw [← pow_two,mul_pow]
    have h1 : (G.Z F)⁻¹ ^ 2 * G.Z F ^ 2 = 1 := by rw [← mul_pow,G.inv_Z,one_pow]
    conv => lhs; lhs; rw [← mul_one ((p^m)^2), ← h1]
    ring

end Ising
