import StateMaximum.Colours

/-!
Weight a path terminating at B by M^(n-|B|) for any positive
integer M. The total weighted count from a large set of starting
rows is bounded below using one expansion choice in every occupied gap.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Trace
variable {α : Type} [DecidableEq α] [Fintype α]
  {L : ℕ → Level α} {H A U W : Finset α} {T : Trace α}
  {K j k n M r m : ℕ}

def weight (n M : ℕ) (U : Finset α) (T : Trace α) :=
  if top T ⊆ U then M^(n-(top T).card) else 0

def mass (L : ℕ → Level α) (H A : Finset α) (n M : ℕ) (U : Finset α) (j : ℕ) :=
  ∑ T ∈ paths L H A j, weight n M U T

private theorem scale (a d : ℕ) (hd : d ≤ a) (hm : 0 < M) (hr : M ≤ m * 2^r) :
    M^(n-a) ≤ m^d * M^(n-(a+d)) * 2^(r*a) := by
  calc
    _ ≤ M^(d+(n-(a+d))) := Nat.pow_le_pow_right hm (by omega)
    _ ≤ (m*2^r)^d * M^(n-(a+d)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
    _ ≤ _ := by
      rw [mul_pow,← pow_mul,mul_right_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd))

private theorem children (ha : top T ⊆ (L (j+1)).prune H U m) (hu : Disjoint U H)
    (hm : 0 < M) (hr : M ≤ m * 2^r) :
    M^(n-(top T).card) ≤
      (∑ B ∈ possibilities L H (j+1) T, weight n M U (B::T)) * 2^(r*(top T).card) := by
  obtain ⟨d,hd,hcount⟩ := (L (j+1)).expansion_count H (top T) U ha hu
  let F := U.powerset.filter (fun B =>
    (L (j+1)).Expansion H (top T) B ∧ B.card = (top T).card + d)
  have hc : m^d ≤ F.card := hcount
  have hs : F ⊆ possibilities L H (j+1) T :=
    fun B h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  refine le_trans (scale _ _ hd hm hr) (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ F.card * M^(n-((top T).card+d)) := Nat.mul_le_mul_right _ hc
    _ = ∑ B ∈ F, weight n M U (B::T) := by
      rw [show F.card * M^(n-((top T).card+d)) = ∑ _B ∈ F, M^(n-((top T).card+d)) by simp]
      apply sum_congr rfl
      intro B hb
      obtain ⟨hs,_,he⟩ := mem_filter.mp hb
      simp only [weight,top_cons,if_pos (mem_powerset.mp hs),he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

theorem mass_step (hu : Disjoint U H) (hm : 0 < M) (hr : M ≤ m * 2^r) :
    mass L H A n M ((L (j+1)).prune H U m) j ≤
    mass L H A n M U (j+1) * 2^(r*(A.card*2^j)) := by
  rw [mass,mass,sum_step,sum_mul]
  apply sum_le_sum
  intro T ht
  rw [weight]
  split
  · rename_i h
    exact (children h hu hm hr).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (size ht))))
  · exact Nat.zero_le _

def removed (H W : Finset α) (m : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range k, (H.card + W.card) * m (i+1)

theorem mass_chain (m : ℕ → ℕ) (hk : k ≤ K) (hu : Disjoint U H) (hm : 0 < M)
    (hr : ∀ i < k, M ≤ m (i+1) * 2^(5+(K-i)))
    (hw : ∀ i < k, ∀ p, (L (i+1)).target p ∈ W) :
    ∃ B ⊆ U, U.card ≤ B.card + removed H W m k ∧
      ∀ A ⊆ B, M^(n-A.card) ≤ mass L H A n M U k * 2^(budget 5 K A.card k) := by
  induction k generalizing U with
  | zero =>
    refine ⟨U,Subset.rfl,by simp [removed],?_⟩
    intro A ha
    have hd := Disjoint.mono_left ha hu
    simp [mass,paths,hd,budget,weight,ha]
  | succ k ih =>
    let V := (L (k+1)).prune H U (m (k+1))
    have hv : V ⊆ U := filter_subset _ _
    have hd := Disjoint.mono_left hv hu
    obtain ⟨B,hb,hc,hw'⟩ := ih (by omega) hd
      (fun i hi => hr i (by omega)) (fun i hi => hw i (by omega))
    refine ⟨B,hb.trans hv,?_,?_⟩
    · have h := (L (k+1)).prune_loss H U (hw k (by omega)) (m (k+1))
      have he := card_sdiff_add_card_eq_card hv
      change (U \ V).card ≤ _ at h
      rw [removed,sum_range_succ,← removed]
      omega
    · intro A ha
      have hf : mass L H A n M V k ≤
          mass L H A n M U (k+1) * 2^((5+(K-k))*(A.card*2^k)) :=
        mass_step hu hm (hr k (by omega))
      refine le_trans (hw' A ha) ?_
      conv_rhs => rw [budget,sum_range_succ,← budget,add_comm (budget _ _ _ _),pow_add,← mul_assoc]
      exact Nat.mul_le_mul_right _ hf

end StateMaximum.Trace
