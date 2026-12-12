import StateMaximum.TraceTails
import StateMaximum.Overflow

/-!
Bootstrap a small initial fraction of high offers via a sequence
of integer thresholds. Each transition costs at most 2^(-j-4)
of the total mass.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

structure OverflowOK (N : ℝ) (D T i K : ℕ) (B : ℕ → ℕ) (a u : ℝ) : Prop where
  start : 8 * ((D:ℝ) + (∑ t ∈ range T, exp (u*(t+1) - a*i)) * (96*N)) ≤
    D * ((B 0:ℝ) + 1)
  decay : ∀ j < K, 2^(j+4) * B j ^ 2 ≤ D * (B (j+1) + 1)
  last : B K = 0

variable {α β : Type} [DecidableEq α] [Fintype α] {J : β → ℕ → α} {Ω : Finset β}
  {a u : ℝ} {D T i K : ℕ} {B : ℕ → ℕ}

def exceeded (Ω : Finset β) (J : β → ℕ → α) (T i : ℕ) (B : ℕ → ℕ) (j : ℕ) :=
  Ω.filter (fun w => B j < offers (J w) ((i+1)+j) T)

theorem initial_fraction (sc : Scales α D T a u) (sample : ∀ t < T, Upper Ω J D t)
    (hc : OverflowOK (den α) D T i K B a u) :
    8 * (exceeded Ω J T i B 0).card ≤ Ω.card := by
  let F := exceeded Ω J T i B 0
  have he : F.card * (B 0 + 1) ≤ ∑ w ∈ Ω, offers (J w) (i+1) T := by
    have hu : F.card * (B 0 + 1) = ∑ _w ∈ F, (B 0 + 1) := by simp
    rw [hu]
    refine le_trans ?_ (sum_le_sum_of_subset (show F ⊆ Ω from filter_subset _ _))
    exact sum_le_sum (fun w hw => (mem_filter.mp hw).2)
  have he' : (F.card:ℝ) * ((B 0:ℝ)+1) ≤ ∑ w ∈ Ω, (offers (J w) (i+1) T : ℝ) :=
    by exact_mod_cast he
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr sc.positive
  have hp : 0 < (D:ℝ) * ((B 0:ℝ)+1) :=
    mul_pos hD (by linarith [Nat.cast_nonneg (α := ℝ) (B 0)])
  have hu := (mul_le_mul_of_nonneg_left he' hD.le).trans (first_level sc sample i)
  have hf := mul_le_mul_of_nonneg_right hc.start (Nat.cast_nonneg Ω.card)
  have hz : (8:ℝ) * F.card ≤ Ω.card := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hu,hf]
  exact_mod_cast hz

theorem crossing_fraction (sc : Scales α D T a u) (sample : ∀ t < T, Upper Ω J D t)
    (hc : OverflowOK (den α) D T i K B a u) {j : ℕ} (hj : j < K) :
    2^(j+4) * (exceeded Ω J T i B (j+1)).card ≤
      2^(j+4) * (exceeded Ω J T i B j).card + Ω.card := by
  let old := exceeded Ω J T i B j
  let bad := Ω.filter (fun w =>
    offers (J w) ((i+1)+j) T ≤ B j ∧ B (j+1)+1 ≤ offers (J w) ((i+1)+j+1) T)
  have hsub : exceeded Ω J T i B (j+1) ⊆ old ∪ bad := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    rcases lt_or_ge (B j) (offers (J w) ((i+1)+j) T) with hs | hs
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hs,he⟩)
  have hv := overflow_bound (show 0 < i+1+j by omega) (B j) (B (j+1)+1) T sample
  have hu : 2^(j+4) * bad.card ≤ Ω.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos sc.positive (show 0 < B (j+1)+1 by omega))
    calc
      _ = 2^(j+4) * (D * (bad.card * (B (j+1)+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
      _ = (2^(j+4) * B j ^ 2) * Ω.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hc.decay j hj)
  refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left hu _

theorem overflow_tail (sc : Scales α D T a u) (sample : ∀ t < T, Upper Ω J D t)
    (hc : OverflowOK (den α) D T i K B a u) :
    4 * (Ω.filter (fun w => offers (J w) (i+1+K) T ≠ 0)).card ≤ Ω.card := by
  have he : ∀ j ≤ K, 2^(j+3) * (exceeded Ω J T i B j).card + Ω.card ≤
      2^(j+1) * Ω.card := by
    intro j hj
    induction j with
    | zero =>
      have hi := initial_fraction sc sample hc
      norm_num
      omega
    | succ j ih =>
      have hu := crossing_fraction sc sample hc hj
      have hv := ih (by omega)
      rw [show j+1+3 = j+4 by omega,pow_succ (2:ℕ) (j+1)]
      rw [pow_succ (2:ℕ) (j+3),mul_right_comm _ 2,mul_right_comm _ 2] at hu
      rw [show j+4 = (j+3)+1 by omega,pow_succ,mul_right_comm _ 2]
      rw [mul_right_comm _ 2 Ω.card]
      omega
  have hs : Ω.filter (fun w => offers (J w) (i+1+K) T ≠ 0) = exceeded Ω J T i B K := by
    ext w
    simp [exceeded,hc.last,Nat.pos_iff_ne_zero]
  rw [hs]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(K+1) by positivity)
  have hz := he K le_rfl
  rw [← mul_assoc,show 2^(K+1)*4 = 2^(K+3) by ring]
  omega

end StateMaximum.Allocation
