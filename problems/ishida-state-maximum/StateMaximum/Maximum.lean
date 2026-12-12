import StateMaximum.Dyadic
import Mathlib.Data.Nat.Find

/-!
The maximum over all strict complete markets. Scores need not be
normalized and need not form a finite type. The possible count values
are bounded by the unrestricted grid envelope.
-/

open Finset StableMatching Filter
open scoped Classical
noncomputable section

namespace StateMaximum

def maximum (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ I : Market n, I.states.card = k) (envelope n)

theorem maximum_attained (n : ℕ) : ∃ I : Market n, I.states.card = maximum n := by
  let I := RandomBlock.lists (n := n) (h := n) (fun _ => Equiv.refl _)
  exact Nat.findGreatest_spec (P := fun k => ∃ J : Market n, J.states.card = k)
    I.state_upper ⟨I,rfl⟩

theorem le_maximum {n : ℕ} (I : Market n) : I.states.card ≤ maximum n :=
  Nat.le_findGreatest (P := fun k => ∃ J : Market n, J.states.card = k)
    I.state_upper ⟨I,rfl⟩

theorem maximum_pos (n : ℕ) : 0 < maximum n := by
  obtain ⟨I,hI⟩ := maximum_attained n
  rw [← hI]
  exact card_pos.mpr ⟨∅,Market.mem_states.mpr .start⟩

theorem pointed_pos (n : ℕ) : 0 < pointed n := by
  obtain ⟨h,hh,hp,_⟩ := pointed_max n
  exact hp.trans_le (point_le hh)

theorem maximum_bounds {n : ℕ} (hbig : 24 ≤ Nat.log 2 (Nat.log 2 n)) :
    n^(Nat.log 2 (Nat.log 2 n)) * maximum n ≤ n^268 * pointed n ∧
    pointed n ≤ n^(Nat.log 2 (Nat.log 2 n) + 20000080015) * maximum n := by
  obtain ⟨hu,J,hl⟩ := logarithmic_correction hbig
  obtain ⟨I,hI⟩ := maximum_attained n
  exact ⟨hI ▸ hu I,hl.trans (Nat.mul_le_mul_left _ (le_maximum J))⟩

theorem eventually_loglog (k : ℕ) : ∀ᶠ n : ℕ in atTop, k ≤ Nat.log 2 (Nat.log 2 n) := by
  filter_upwards [eventually_ge_atTop (2^(2^k) : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)

theorem superpolynomial (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^k * maximum n < pointed n := by
  filter_upwards [eventually_loglog (269+k)] with n hn
  have hb : 24 ≤ Nat.log 2 (Nat.log 2 n) := by omega
  have hp := (in_band hb).n_big
  have he : n^(268+k) < n^(Nat.log 2 (Nat.log 2 n)) :=
    pow_lt_pow_right₀ (by omega : 1 < n) (by omega : 268+k < Nat.log 2 (Nat.log 2 n))
  have hu := (Nat.mul_lt_mul_of_pos_right he (maximum_pos n)).trans_le (maximum_bounds hb).1
  rw [pow_add,mul_assoc] at hu
  exact lt_of_mul_lt_mul_left hu (Nat.zero_le _)

end StateMaximum
