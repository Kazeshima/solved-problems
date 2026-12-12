import StateMaximum.Forcing
import StateMaximum.Growth

/-!
The record table is indexed by a holder set H and root set A.
Its weighted count is bounded below using pruning and expansion.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open StateMaximum
variable {n h k g b K M u : ℕ} (I : Market n) {H A W : Finset (Agent n)}

abbrev Entry (n : ℕ) :=
  Σ _ : Finset (Agent n), Σ _ : Finset (Agent n), StateMaximum.Trace (Agent n)

def largeSets (h k b : ℕ) :=
  (powersetCard h univ).filter (fun H => b ≤ (I.frontier (h-k) H \ H).card)

def traces (h k : ℕ) (H A : Finset (Agent n)) :=
  (Trace.paths (I.levels h) H A k).filter (fun T => Trace.top T ⊆ I.frontier (h-k) H \ H)

def records (h k b g : ℕ) : Finset (Entry n) :=
  (I.largeSets h k b).sigma fun H =>
    (powersetCard g univ).sigma fun A => I.traces h k H A

def enlarged (e : Entry n) := e.1 ∪ Trace.top e.2.2

def recordWeight (M : ℕ) (e : Entry n) := M^(n-(Trace.top e.2.2).card)

theorem mem_records {e : Entry n} :
    e ∈ I.records h k b g ↔
      e.1 ∈ I.largeSets h k b ∧ e.2.1.card = g ∧
      e.2.2 ∈ Trace.paths (I.levels h) e.1 e.2.1 k ∧
      Trace.top e.2.2 ⊆ I.frontier (h-k) e.1 \ e.1 := by
  simp only [records,traces,mem_sigma,mem_filter,mem_powersetCard,
    subset_univ,true_and]

theorem record_sum (h k b g M : ℕ) :
    (∑ e ∈ I.records h k b g, recordWeight M e) =
      ∑ H ∈ I.largeSets h k b, ∑ A ∈ powersetCard g univ,
        Trace.mass (I.levels h) H A n M (I.frontier (h-k) H \ H) k := by
  rw [records,sum_sigma]
  apply sum_congr rfl
  intro H _
  rw [sum_sigma]
  apply sum_congr rfl
  intro A _
  rw [traces,sum_filter]
  rfl

variable {I}

theorem Initial.record_lower (hw : I.Initial W) (m : ℕ → ℕ)
    (hk : k ≤ K) (hn : k ≤ W.card) (hm : 0 < M)
    (hr : ∀ i < k, M ≤ m (i+1) * 2^(5+(K-i)))
    (hu : u + (∑ i ∈ range k, (W.card + W.card) * m (i+1)) ≤ b) :
    (I.largeSets W.card k b).card * u.choose g * M^(n-g) ≤
      (∑ e ∈ I.records W.card k b g, recordWeight M e) * 2^(7*(g*2^K)) := by
  rw [I.record_sum, sum_mul, mul_assoc]
  calc
    _ = ∑ _H ∈ I.largeSets W.card k b, u.choose g * M^(n-g) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro H hh
      obtain ⟨hc,hl⟩ := mem_filter.mp hh
      have hh' := (mem_powersetCard.mp hc).2
      let U := I.frontier (W.card-k) H \ H
      have hdis : Disjoint U H := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
      obtain ⟨B,hsub,hc',hroot⟩ := Trace.mass_chain (n := n) (L := I.levels W.card)
        m hk hdis hm hr (fun i hi => hw.level_targets i (by omega))
      have hb : u ≤ B.card := by
        have hle : u + Trace.removed H W m k ≤ U.card := by
          rw [Trace.removed,hh']
          exact hu.trans hl
        exact Nat.le_of_add_le_add_right (hle.trans hc')
      rw [sum_mul]
      calc
        _ ≤ (powersetCard g B).card * M^(n-g) := by
          rw [card_powersetCard]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_choose g hb)
        _ = ∑ _A ∈ powersetCard g B, M^(n-g) := by simp
        _ ≤ ∑ A ∈ powersetCard g B,
          Trace.mass (I.levels W.card) H A n M U k * 2^(7*(g*2^K)) := by
          apply sum_le_sum
          intro A ha
          obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
          rw [← he]
          exact (hroot A hs).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide) (Trace.budget_le 5 A.card hk)))
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun A ha => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ha).2⟩
          · exact fun _ _ _ => Nat.zero_le _

end StableMatching.Market
