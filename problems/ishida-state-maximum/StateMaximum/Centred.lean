import StateMaximum.Allocation
import StateMaximum.Tilt

/-!
Scalar centering by a times the current mean, with u=a/N. The
identity for arbitrary functions in 'shifted_update' encompasses
both potential signs in (28).
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α : Type} [DecidableEq α] (j : ℕ → α) (a u : ℝ)

def centred (t : ℕ) (r : Option α) : ℝ :=
  a * values j t r - u * (t+1)

def low (t : ℕ) := a * small j t - u * (t+1)

def pairMin (t : ℕ) :=
  min (centred j a u t (some (j t))) (centred j a u t (some (j (t+1))))

theorem low_next (ha : 0 ≤ a) (hu : 0 ≤ u) (t : ℕ) :
    low j a u (t+1) - u ≤ pairMin j a u t + a := by
  have hm := two_draws j t
  have he : (small j (t+1) : ℝ) ≤ ordinary j t (j t) + 1 := by
    exact_mod_cast hm.trans (Nat.succ_le_succ (min_le_left _ _))
  have hf : (small j (t+1) : ℝ) ≤ ordinary j t (j (t+1)) + 1 := by
    exact_mod_cast hm.trans (Nat.succ_le_succ (min_le_right _ _))
  rw [← sub_le_iff_le_add, pairMin,le_min_iff]
  unfold low centred
  simp only [values,Option.elim_some,Nat.cast_succ]
  constructor <;> linarith [mul_le_mul_of_nonneg_left he ha,mul_le_mul_of_nonneg_left hf ha]

variable [Fintype α]

def den (α : Type) [Fintype α] := (Fintype.card (Option α) : ℝ)

def P (t : ℕ) := ∑ r, energy (centred j a u t r)
def V (t : ℕ) := ∑ r, slope (centred j a u t r)

theorem P_nonneg (t : ℕ) : 0 ≤ P j a u t :=
  sum_nonneg (fun _ _ => (energy_pos _).le)

theorem V_upper (t : ℕ) : V j a u t ≤ P j a u t :=
  sum_le_sum (fun _ _ => slope_upper _)

theorem centred_sum (hs : den α * u = a) (t : ℕ) : ∑ r, centred j a u t r = 0 := by
  unfold centred
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,load_sum,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_succ,← mul_assoc,show (Fintype.card (Option α) : ℝ) * u = a from hs,sub_self]

theorem low_energy (t : ℕ) : energy (low j a u t) ≤ P j a u t := by
  have he : ∃ r : Option α, values j t r = small j t := by
    rcases le_total (current j t) (ordinary j t (j t)) with h | h
    · exact ⟨none,(min_eq_left h).symm⟩
    · exact ⟨some (j t),(min_eq_right h).symm⟩
  obtain ⟨r,hr⟩ := he
  unfold low
  rw [← hr]
  exact single_le_sum (f := fun r => energy (centred j a u t r))
    (fun _ _ => (energy_pos _).le) (mem_univ r)

theorem shifted_update (g : ℝ → ℝ) (t : ℕ) :
    (∑ r, g (centred j a u (t+1) r)) =
      (∑ r, g (centred j a u t r - u)) +
        (g (low j a u t - u + a) - g (low j a u t - u)) := by
  let f : ℕ → ℝ := fun x => g (a*x - u*((t+1 : ℕ)+1))
  have he : ∀ r, f (values j (t+1) r) = g (centred j a u (t+1) r) := fun _ => rfl
  have hf : ∀ r, f (values j t r) = g (centred j a u t r - u) := by
    intro r
    unfold f centred
    congr 1
    push_cast
    ring
  have h1 : f (small j t + 1) = g (low j a u t - u + a) := by
    unfold f low
    congr 1
    push_cast
    ring
  have h2 : f (small j t) = g (low j a u t - u) := by
    unfold f low
    congr 1
    push_cast
    ring
  have hv := potential_step j f t
  simp only [he,hf,h1,h2] at hv
  linarith

theorem V_next (ha : 0 ≤ a) (hu : 0 ≤ u) (hs : u ≤ 1) (t : ℕ) :
    V j a u t - 2*u * P j a u t ≤ V j a u (t+1) := by
  unfold V P
  rw [shifted_update,mul_sum,← sum_sub_distrib]
  exact le_add_of_le_of_nonneg (sum_le_sum (fun _ _ => slope_shift hu hs _))
    (sub_nonneg.mpr (slope_mono (le_add_of_nonneg_right ha)))

theorem P_next (hu : 0 ≤ u) (hs : u ≤ 1) (t : ℕ) :
    P j a u (t+1) ≤ P j a u t - u * V j a u t + u^2 * P j a u t +
      jump a (low j a u t - u) := by
  unfold P V jump
  rw [shifted_update,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact add_le_add_right (sum_le_sum (fun _ _ => own_shift hu hs _)) _

theorem P_grow (ha : 0 ≤ a) (hb : a ≤ 1/2) (hu : 0 ≤ u) (hs : u ≤ 1/2) (t : ℕ) :
    P j a u (t+1) ≤ 3 * P j a u t := by
  have he : (∑ r, energy (centred j a u t r - u)) ≤ 2 * P j a u t := by
    rw [P,mul_sum]
    exact sum_le_sum fun _ _ => energy_shift hu hs _
  have hf := (jump_simple ha hb hu (low j a u t)).trans (low_energy j a u t)
  unfold jump at hf
  conv_lhs => rw [P,shifted_update]
  linarith

/-- Two consecutive draws control the drift of the second step. -/
theorem point_drift (ha : 0 ≤ a) (hb : a ≤ 1/2) (hu : 0 ≤ u) (hs : u ≤ 1/2) (t : ℕ) :
    P j a u (t+2) - P j a u (t+1) ≤
      -(u * V j a u t) + 5*u^2 * P j a u t +
        (a * slope (pairMin j a u t) + 4*a^2 * energy (pairMin j a u t)) := by
  have hj := (jump_mono ha (low_next j a u ha hu t)).trans
    (jump_shift ha hb (pairMin j a u t))
  have hv := mul_le_mul_of_nonneg_left (V_next j a u ha hu (by linarith) t) hu
  have hp := mul_le_mul_of_nonneg_left (P_grow j a u ha hb hu hs t) (sq_nonneg u)
  have he := P_next j a u hu (by linarith) (t+1)
  linarith

end StateMaximum.Allocation
