import StateMaximum.Centred
import StateMaximum.Empirical
import StateMaximum.Sampling

/-!
Compare two consecutive adaptive samples to two independent uniform
draws from all N loads. The cost may be negative. Shift by the single
constant M before applying the conditional probability bounds.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [DecidableEq α] [Fintype α] {J : β → ℕ → α} {Ω : Finset β}
  {a u : ℝ} {D t : ℕ}

private def cost (j : ℕ → α) (a u M : ℝ) (t : ℕ) (i k : Option α) : ℝ :=
  charge a (min (centred j a u t i) (centred j a u t k)) + M

omit [Fintype α] in
private theorem cost_nonneg (j : ℕ → α) (ha : 0 ≤ a)
    {M : ℝ} (hm : exp (u*(t+1)) ≤ M) (i k : Option α) :
    0 ≤ cost j a u M t i k := by
  apply charge_safe ha
  refine le_trans (exp_le_exp_of_le ?_) hm
  rw [neg_le,le_min_iff]
  unfold centred
  constructor <;> linarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (values j t i)),
    mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (values j t k))]

private theorem cost_sum (j : ℕ → α) (ha : 0 ≤ a) (hb : a ≤ 1/1000)
    (hs : den α * u = a) {M : ℝ} (hm : exp (u*(t+1)) ≤ M) :
    (∑ i, ∑ k, cost j a u M t (some i) (some k)) ≤
      den α * V j a u t - (3/20)*den α * P j a u t + (den α)^2 + (den α)^2*M := by
  refine (include_current _ (cost_nonneg j ha hm)).trans ?_
  unfold cost
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hv := uniform_pair hb (centred j a u t) (centred_sum j a u hs t)
  unfold den V P
  linarith only [hv]

theorem sampled_charge (ha : 0 ≤ a) (hb : a ≤ 1/1000)
    (hs : den α * u = a)
    (he : ((den α)^2 - (D:ℝ)^2) * exp (u*(t+1)) ≤ (den α)^2)
    (hu : Upper Ω J D t) (hv : Upper Ω J D (t+1)) :
    (D:ℝ)^2 * (∑ w ∈ Ω, charge a (pairMin (J w) a u t)) ≤
      den α * (∑ w ∈ Ω, V (J w) a u t) -
        (3/20)*den α * (∑ w ∈ Ω, P (J w) a u t) + 2*(den α)^2 * Ω.card := by
  let M := exp (u*(t+1))
  let f := fun w r s => cost (J w) a u M t (some r) (some s)
  have had : Adapted J t f := by
    intro w v hw
    funext r s
    simp only [f,cost,centred,values,ordinary,current,flow_agree _ hw]
  have hp := hu.pair hv f (fun w r s => cost_nonneg _ ha (le_refl M) _ _) had
  have hh := hp.trans (sum_le_sum (fun w _ => cost_sum (J w) ha hb hs (le_refl M)))
  change (D:ℝ)^2 * (∑ w ∈ Ω, (charge a (pairMin (J w) a u t) + M)) ≤ _ at hh
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hm : ((den α)^2 - (D:ℝ)^2) * M ≤ (den α)^2 := he
  linarith only [hh,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Ω.card)]

end StateMaximum.Allocation
