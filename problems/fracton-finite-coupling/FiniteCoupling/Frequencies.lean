import FiniteCoupling.Weights
import FiniteCoupling.Polarized

/-! Free pairing energies and the explicit size-dependent threshold.
The lower bound for each nonzero transverse multiplier is 4 divided by
the cycle length. -/

noncomputable section
namespace FiniteCoupling
open Real

variable {n m : ℕ}

def factor (p : Fin n) : ℝ := 2 * sin ((p.val+1 : ℝ) * (π/side n))

def freq (p : Fin n) (r : Fin m) : ℝ := factor p * factor r

def freeMin (n m : ℕ) (g : ℝ) := volume n m * g^2 - g * ∑ p : Fin n, ∑ r : Fin m, freq p r

def fastGap (n m : ℕ) := 16 / volume n m

def limitG (n m : ℕ) :=
  volume n m ^ 2 / 2 + volume n m ^ 3 * (max (side n) (side m))^3 / 4

theorem fastGap_pos (n m : ℕ) : 0 < fastGap n m := div_pos (by norm_num) (volume_pos _ _)

theorem factor_floor (p : Fin n) : 4 / side n ≤ factor p := by
  rw [factor,show (4:ℝ) = 2*2 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sin_floor p) (by norm_num)

theorem factor_nonneg (p : Fin n) : 0 ≤ factor p :=
  (div_nonneg (by norm_num) (side_pos _).le).trans (factor_floor p)

theorem factor_ceiling (p : Fin n) : factor p ≤ 2 := by
  unfold factor
  exact mul_le_of_le_one_right (by norm_num) (sin_le_one _)

theorem fastGap_le (p : Fin n) (r : Fin m) : fastGap n m ≤ freq p r := by
  have he : fastGap n m = (4/side n)*(4/side m) := by
    rw [fastGap,volume,div_mul_div_comm]
    norm_num
  rw [he]
  exact mul_le_mul (factor_floor _) (factor_floor _)
    (div_nonneg (by norm_num) (side_pos _).le) (factor_nonneg _)

theorem free_sum (n m : ℕ) : (∑ p : Fin n, ∑ r : Fin m, freq p r) ≤ 4 * volume n m := by
  calc
    _ ≤ ∑ _p : Fin n, ∑ _r : Fin m, (4:ℝ) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => ?_
      exact (mul_le_mul (factor_ceiling p) (factor_ceiling r) (factor_nonneg _)
        (by norm_num)).trans (by norm_num)
    _ ≤ 4 * volume n m := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,volume,side,
        Nat.cast_succ]
      nlinarith [(Nat.cast_nonneg (α:=ℝ) n),(Nat.cast_nonneg (α:=ℝ) m)]

theorem limitG_floor (hn : 0 < n) (hm : 0 < m) : 4 < limitG n m := by
  have hv : 4 ≤ volume n m := by
    have h := mul_le_mul (side_two hn) (side_two hm) (by norm_num) (side_pos n).le
    exact (by norm_num : (4:ℝ) ≤ 2*2).trans h
  have hp := volume_pos n m
  have hq : 0 < max (side n) (side m) := lt_max_of_lt_left (side_pos _)
  unfold limitG
  exact lt_add_of_lt_of_nonneg (by nlinarith) (by positivity)

theorem freeMin_pos {g : ℝ} (hg : 4 < g) (n m : ℕ) : 0 < freeMin n m g := by
  have hgp : 0 < g := by linarith
  have hs := mul_le_mul_of_nonneg_left (free_sum n m) hgp.le
  unfold freeMin
  linarith [mul_pos (mul_pos (volume_pos n m) hgp) (sub_pos.mpr hg)]

theorem cutoff {g : ℝ} (hg : limitG n m < g) :
    (8*volume n m)^2 < gapSize n m * (g*fastGap n m - 8*volume n m) := by
  have hv := volume_pos n m
  have hd := gapSize_pos n m
  have hf := fastGap_pos n m
  have e : (8*volume n m)^2 = gapSize n m *
      (limitG n m * fastGap n m - 8*volume n m) := by
    have hq : 0 < max (side n) (side m) := lt_max_of_lt_left (side_pos _)
    unfold limitG gapSize fastGap
    field_simp
    ring
  rw [e]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_right hg hf) _) hd

abbrev PairIndex (n m : ℕ) := Fin n × Fin m × Bool
abbrev Fast (n m : ℕ) := PairIndex n m → Bool

def excitation (z : Fast n m) : ℝ :=
  ∑ i, freq i.1 i.2.1 * bit (z i)

theorem excitation_vacuum (n m : ℕ) : excitation (fun _ : PairIndex n m => false) = 0 := by
  simp [excitation,bit]

theorem excitation_gap (z : Fast n m) (hz : z ≠ fun _ => false) :
    fastGap n m ≤ excitation z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have ht : bit (z i) = 1 := by cases e : z i <;> simp_all [bit]
  refine (fastGap_le i.1 i.2.1).trans ?_
  have h := Finset.single_le_sum (f := fun j : PairIndex n m => freq j.1 j.2.1 * bit (z j))
    (fun j _ => mul_nonneg ((fastGap_pos n m).le.trans (fastGap_le j.1 j.2.1))
      (bit_nonneg _)) (Finset.mem_univ i)
  dsimp only at h
  rw [ht,mul_one] at h
  exact h

end FiniteCoupling
