import StateMaximum.CouponSampling

/-! First and second factorial moments of the number of unvisited
receivers. The estimates are uniform over all adapted samplers with
the two one-step bounds. -/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [Fintype α] (Ω : Finset β) (J : β → ℕ → α)

def singleSum (t : ℕ) : ℕ := ∑ u ∈ Ω, missing (J u) t
def pairSum (t : ℕ) : ℕ := ∑ u ∈ Ω, ordered (J u) t

variable {Ω J} {D h t : ℕ}

private theorem unaware (u : β) (r : α) (t k : ℕ)
    (hu : unseenWeight (J u) t k r ≠ 0) : r ∈ unseen (J u) t := by
  by_contra hn
  exact hu (by simp [unseenWeight,hn])

theorem Upper.single_step (hu : Upper Ω J D t) :
    (D-1) * singleSum Ω J t ≤ D * singleSum Ω J (t+1) := by
  have ha : Adapted J t (fun u => unseenWeight (J u) t 1) := by
    intro u v h
    funext r
    simp only [unseenWeight,unseen_agree h]
  have hb := hu.draw_nat _ ha
  simp only [unseen_total,mul_one] at hb
  have he := sum_congr (s₁ := Ω) rfl (fun u _ => missing_step (J u) t)
  rw [sum_add_distrib] at he
  unfold singleSum
  rw [Nat.sub_mul,one_mul,← he,mul_add]
  omega

theorem Lower.single_step (hl : Lower Ω J h t) :
    h * singleSum Ω J (t+1) ≤ (h-1) * singleSum Ω J t := by
  have ha : Adapted J t (fun u => unseenWeight (J u) t 1) := by
    intro u v he
    funext r
    simp only [unseenWeight,unseen_agree he]
  have hb := hl.draw_nat _ (fun u r => unaware u r _ _) ha
  simp only [unseen_total,mul_one] at hb
  have he := sum_congr (s₁ := Ω) rfl (fun u _ => missing_step (J u) t)
  rw [sum_add_distrib] at he
  unfold singleSum
  rw [Nat.sub_mul,one_mul,← he,mul_add]
  omega

theorem Lower.pair_step (hl : Lower Ω J h t) :
    h * pairSum Ω J (t+1) ≤ (h-2) * pairSum Ω J t := by
  have ha : Adapted J t (fun u => unseenWeight (J u) t (missing (J u) t - 1)) := by
    intro u v he
    funext r
    simp only [unseenWeight,missing,unseen_agree he]
  have hb := hl.draw_nat _ (fun u r => unaware u r _ _) ha
  simp only [unseen_total] at hb
  have he := sum_congr (s₁ := Ω) rfl (fun u _ => ordered_step (J u) t)
  rw [sum_add_distrib,← mul_sum] at he
  unfold pairSum
  unfold ordered at *
  rw [Nat.sub_mul,← he,mul_add,mul_left_comm h 2]
  omega

theorem iterate_step (a b : ℕ) (f : ℕ → ℕ) (T : ℕ)
    (hs : ∀ t < T, a * f (t+1) ≤ b * f t) :
    a^T * f T ≤ b^T * f 0 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,mul_assoc]
    calc
      _ ≤ a^t * (b * f t) := Nat.mul_le_mul_left _ (hs _ (Nat.lt_succ_self _))
      _ = b * (a^t * f t) := by ring
      _ ≤ b * (b^t * f 0) := Nat.mul_le_mul_left _ (ih (fun s h => hs s (by omega)))
      _ = _ := by ring

/-- Finite coupon bounds. The lower inequality for U has the power
of D-1, where D=h-l for sampling without replacement in the paper. -/
theorem coupon_moments (T : ℕ) (hh : Fintype.card α = h)
    (hu : ∀ t < T, Upper Ω J D t) (hl : ∀ t < T, Lower Ω J h t) :
    (D-1)^T * (Ω.card*h) ≤ D^T * singleSum Ω J T ∧
    h^T * singleSum Ω J T ≤ (h-1)^T * (Ω.card*h) ∧
    h^T * pairSum Ω J T ≤ (h-2)^T * (Ω.card*(h*(h-1))) := by
  have hi : singleSum Ω J 0 = Ω.card * h := by simp [singleSum,missing,unseen,hh]
  have hj : pairSum Ω J 0 = Ω.card * (h*(h-1)) := by simp [pairSum,ordered,missing,unseen,hh]
  have ha := iterate_step h (h-1) (singleSum Ω J) T (fun t ht => (hl t ht).single_step)
  have hb := iterate_step h (h-2) (pairSum Ω J) T (fun t ht => (hl t ht).pair_step)
  have hc : (D-1)^T * singleSum Ω J 0 ≤ D^T * singleSum Ω J T := by
    clear ha hb
    induction T with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,pow_succ,mul_assoc,mul_left_comm]
      calc
        _ ≤ (D-1) * (D^t * singleSum Ω J t) :=
          Nat.mul_le_mul_left _ (ih (fun s hs => hu s (by omega)) (fun s hs => hl s (by omega)))
        _ = D^t * ((D-1) * singleSum Ω J t) := by ring
        _ ≤ D^t * (D * singleSum Ω J (t+1)) :=
          Nat.mul_le_mul_left _ (hu _ (Nat.lt_succ_self _)).single_step
        _ = _ := by ring
  rw [hi] at ha hc
  rw [hj] at hb
  exact ⟨hc,ha,hb⟩

end StateMaximum.Allocation
