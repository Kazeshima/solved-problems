import StableMatching.Layers
import StableMatching.Collisions

/-!
The precise equality condition for any prescribed proposal total.
With n−1 distinct first destinations, the first j later offers are
independent of the schedule as a set. The destination of the initial
collision and the j later destinations must be distinct until they
cover n−1 receivers. For each k the equality condition only tests
prefixes before the k-th later offer.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (f : Event n) (T : History n)

def FullGrowth : Prop := ∀ X, I.Reach X → (X \ I.first).card < (T \ I.first).card →
  (I.seen f X).card = min (n-1) ((X \ I.first).card+1)

private def through (I : Market n) (k : ℕ) :=
  I.states.filter (fun Y => (Y \ I.first).card ≤ k)

variable {I f T} {X Y : History n} {k : ℕ}

private theorem through_zero (I : Market n) : (through I 0).card = 2^n := by
  have heq : through I 0 = I.first.powerset := by
    ext Y
    simp only [through,mem_filter,states,mem_powerset,Nat.le_zero,card_eq_zero,
      sdiff_eq_empty_iff_subset]
    exact ⟨And.right,fun h => ⟨⟨subset_univ _,first_reach h⟩,h⟩⟩
  rw [heq,card_powerset,first_card]

private theorem through_succ (I : Market n) (k : ℕ) :
    (through I (k+1)).card = (through I k).card + (I.level (k+1)).card := by
  have hs : through I k ⊆ through I (k+1) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, Nat.le_succ_of_le (mem_filter.mp h).2⟩
  have heq : through I (k+1) \ through I k = I.level (k+1) := by
    ext Y
    simp only [through,level,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨⟨hy,hk⟩,hn⟩
      have hh : ¬ (Y \ I.first).card ≤ k := fun h => hn ⟨hy,h⟩
      exact ⟨hy,by omega⟩
    · rintro ⟨hy,hk⟩
      exact ⟨⟨hy,hk.le⟩, fun h => by omega⟩
  rw [←heq, Nat.add_comm (through I k).card, card_sdiff_add_card_eq_card hs]

private theorem through_last (ht : I.Terminal T) :
    through I (T \ I.first).card = I.states := by
  apply Subset.antisymm (filter_subset _ _)
  intro Y hy
  have hs := ht.contains (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨hy,card_le_card (sdiff_subset_sdiff hs (Subset.refl _))⟩

namespace Collision
variable (hc : I.Collision f)
include hc

theorem layer_optimal (ht : I.Terminal T) (hx : I.Reach X)
    (hl : (X \ I.first).card < (T \ I.first).card) :
    2^(n-((X \ I.first).card+2)) ≤ (I.level ((X \ I.first).card+1)).card ∧
    ((I.level ((X \ I.first).card+1)).card = 2^(n-((X \ I.first).card+2)) ↔
      (I.seen f X).card = min (n-1) ((X \ I.first).card+1)) := by
  have h1 := card_le_card (hc.cover ht hx hl)
  rw [hc.distinct] at h1
  have h2 : (I.seen f X).card ≤ (X \ I.first).card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  rw [hc.layer_formula ht hx hl]
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  constructor
  · intro he
    by_contra hn
    have hs : n-((X \ I.first).card+2) < n-((I.seen f X).card+1) := by omega
    exact (Nat.pow_lt_pow_right (show 1 < 2 by decide) hs).ne he.symm
  · intro he
    rw [show n-((I.seen f X).card+1) = n-((X \ I.first).card+2) by omega]

private theorem cumulative (ht : I.Terminal T) (hk : k ≤ (T \ I.first).card) :
    bound n k ≤ (through I k).card ∧
    ((through I k).card = bound n k ↔
      ∀ X, I.Reach X → (X \ I.first).card < k →
        (I.seen f X).card = min (n-1) ((X \ I.first).card+1)) := by
  induction k with
  | zero =>
    rw [through_zero,bound]
    exact ⟨le_refl _,⟨fun _ _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨hl,heq⟩ := ih (by omega)
    obtain ⟨X,hx,_,hxk⟩ := ht.reach.truncate (show k ≤ (T \ I.first).card by omega)
    have hstep := hc.layer_optimal ht hx (by omega)
    rw [hxk] at hstep
    rw [through_succ, bound]
    refine ⟨Nat.add_le_add hl hstep.1,?_⟩
    constructor
    · intro he Y hy hyk
      have hprev : (through I k).card = bound n k := by omega
      by_cases h : (Y \ I.first).card < k
      · exact heq.mp hprev Y hy h
      have hs := hc.layer_optimal ht hy (by omega)
      have hh : (Y \ I.first).card = k := by omega
      exact hs.2.mp (by rw [hh]; omega)
    · intro hall
      have hprev := heq.mpr (fun Y hy hyk => hall Y hy (by omega))
      have he := hall X hx (by omega)
      rw [hxk] at he
      rw [hprev,hstep.2.mpr he]

theorem optimal_iff (ht : I.Terminal T) :
    I.states.card = bound n (T.card-n) ↔ I.FullGrowth f T := by
  have h := (hc.cumulative ht (le_refl _)).2
  rw [through_last ht] at h
  have heq : (T \ I.first).card = T.card-n := by rw [card_sdiff ht.first_subset,first_card]
  rw [←heq]
  exact h

end Collision

/-- All equality cases for arbitrary complete balanced profiles. -/
theorem fixed_total_iff (hn' : 0 < n) (ht : I.Terminal T) :
    I.states.card = bound n (T.card-n) ↔
      T.card = n ∨ ∃ f, I.Collision f ∧ I.FullGrowth f T := by
  constructor
  · intro he
    by_cases h : T.card = n
    · exact .inl h
    have hf := card_le_card ht.first_subset
    rw [first_card] at hf
    have hq : n < T.card := by omega
    have hn : 2 ≤ n := by
      have := ht.ceiling
      by_contra hh
      have hsmall : n = 1 := by omega
      have : n*(n-1)+1 = 1 := by rw [hsmall]
      omega
    have hd := single_collision ht hn hq he
    obtain ⟨f,hc⟩ := collision_exists (by omega) hd
    exact .inr ⟨f,hc,(hc.optimal_iff ht).mp he⟩
  · rintro (he | ⟨f,hc,hg⟩)
    · have h0 : (T \ I.first).card = 0 := by
        rw [card_sdiff ht.first_subset,first_card,he,Nat.sub_self]
      rw [←through_last ht,h0,through_zero,he,Nat.sub_self,bound]
    · exact (hc.optimal_iff ht).mpr hg

end StableMatching.Market
