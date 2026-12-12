import StateMaximum.DriftAlgebra
import StateMaximum.DriftSampling

/-!
A finite version of Lemma 7. The hypotheses on D hold at all the
times used in the paper once h is sufficiently large, with N=h+1,
D=h-l, 0<a<=1/1000 fixed and u=a/N. No lower bound on untouched
receivers and no sampling independence are required for this step.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [DecidableEq α] [Fintype α] {J : β → ℕ → α} {Ω : Finset β}
  {a u : ℝ} {D T : ℕ}

theorem den_ge (α : Type) [Fintype α] : 1 ≤ den α := by
  simp [den,Fintype.card_option]

structure Scales (α : Type) [Fintype α] (D T : ℕ) (a u : ℝ) : Prop where
  positive : 0 < D
  upper : (D:ℝ)^2 ≤ (den α)^2
  close : (den α)^2 - (D:ℝ)^2 ≤ a*(den α)^2
  a_min : 0 ≤ a
  a_max : a ≤ 1/1000
  u_min : 0 ≤ u
  scale : den α * u = a
  shift : ((den α)^2 - (D:ℝ)^2) * exp (u*(T+1)) ≤ (den α)^2

omit [DecidableEq α] in
theorem Scales.u_max (sc : Scales α D T a u) : u ≤ 1/2 := by
  linarith [sc.scale,sc.a_max,mul_le_mul_of_nonneg_right (den_ge α) sc.u_min]

private theorem initial_energy (sc : Scales α D T a u) (j : ℕ → α) :
    P j a u 0 ≤ 4 * den α := by
  have he : ∀ i, |centred j a u 0 i| ≤ 1/2 := by
    intro i
    have hm : (values j 0 i : ℝ) ≤ 1 := by cases i <;> simp [values]
    have hn : (0:ℝ) ≤ values j 0 i := Nat.cast_nonneg _
    unfold centred
    simp only [Nat.cast_zero,zero_add,mul_one,abs_le]
    constructor <;> linarith [sc.a_max,sc.u_max,sc.u_min,
      mul_le_mul_of_nonneg_left hm sc.a_min,mul_nonneg sc.a_min hn]
  have bounded : ∀ x : ℝ, |x| ≤ 1/2 → exp x ≤ 2 := by
    intro x h
    linarith [le_abs_self (exp x - 1),abs_exp_sub_one_le (h.trans (by norm_num))]
  calc
    _ ≤ ∑ _i : Option α, (4:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold energy
      linarith [bounded _ (he i),bounded (-(centred j a u 0 i)) (by rw [abs_neg]; exact he i)]
    _ = _ := by simp [den,mul_comm]

def mass (Ω : Finset β) (J : β → ℕ → α) (a u : ℝ) (t : ℕ) :=
  ∑ w ∈ Ω, P (J w) a u t

theorem mass_drift (sc : Scales α D T a u) (sample : ∀ t < T, Upper Ω J D t)
    {t : ℕ} (ht : t+2 ≤ T) :
    den α * (mass Ω J a u (t+2) - mass Ω J a u (t+1)) ≤
      -(a * mass Ω J a u (t+1))/24 + 4*a*den α*Ω.card := by
  have he : ((den α)^2 - (D:ℝ)^2) * exp (u*(t+1)) ≤ (den α)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp_of_le ?_)
      (sub_nonneg.mpr sc.upper)) sc.shift
    exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr (by omega)) 1) sc.u_min
  have hq := sampled_charge sc.a_min sc.a_max sc.scale he (sample t (by omega))
    (sample (t+1) ht)
  have ha : a ≤ 1/2 := by linarith [sc.a_max]
  have grow : mass Ω J a u (t+1) ≤ 3 * mass Ω J a u t := by
    rw [mass,mass,mul_sum]
    exact sum_le_sum fun _ _ => P_grow _ _ _ sc.a_min ha sc.u_min sc.u_max _
  have hn : 0 < (D:ℝ)^2 := pow_pos (Nat.cast_pos.mpr sc.positive) _
  refine drift_algebra (den_ge α) hn sc.upper sc.close sc.a_min sc.a_max sc.u_min sc.scale
    (sum_nonneg (fun _ _ => P_nonneg _ _ _ _)) grow
    (sum_le_sum (fun _ _ => V_upper _ _ _ _)) (Nat.cast_nonneg _) hq ?_
  unfold mass
  rw [← sum_sub_distrib,mul_sum,← sum_neg_distrib,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  unfold charge
  linarith only [point_drift (J w) a u sc.a_min ha sc.u_min sc.u_max t]

/-- Divide by the nonzero sample count to obtain E P_t <= 96 N. -/
theorem potential_bound (sc : Scales α D T a u) (sample : ∀ t < T, Upper Ω J D t)
    (t : ℕ) (ht : t ≤ T) : mass Ω J a u t ≤ 96 * den α * Ω.card := by
  have h0 : mass Ω J a u 0 ≤ 4 * den α * Ω.card := by
    refine (sum_le_sum (s := Ω) (fun w _ => initial_energy sc (J w))).trans ?_
    simp [mul_comm]
  have hn := mul_nonneg (show 0 ≤ den α by linarith [den_ge α])
    (Nat.cast_nonneg Ω.card)
  induction t with
  | zero => linarith only [h0,hn]
  | succ t ih =>
    cases t with
    | zero =>
      have grow : mass Ω J a u 1 ≤ 3 * mass Ω J a u 0 := by
        rw [mass,mass,mul_sum]
        exact sum_le_sum fun _ _ => P_grow _ _ _ sc.a_min (by linarith [sc.a_max])
          sc.u_min sc.u_max 0
      linarith only [grow,h0,hn]
    | succ t =>
      exact drift_bootstrap (den_ge α) sc.a_max (ih (by omega))
        (mass_drift sc sample ht)

end StateMaximum.Allocation
