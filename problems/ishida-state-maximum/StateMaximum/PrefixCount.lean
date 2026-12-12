import StateMaximum.Prefix

/-!
The product formula with independent caps. The factors refer to runs
against each inactive set plus one additional proposer.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {X : History n} {B : Agent n → ℕ}
  {K : Finset (Agent n)}

def prefixes (B : Agent n → ℕ) : Finset (History n) := (univ : History n).powerset.filter (I.PrefixRun B)

theorem mem_prefixes : X ∈ I.prefixes B ↔ I.PrefixRun B X := by
  simp [prefixes]

private def extent (B : Agent n → ℕ) (K : Finset (Agent n)) (p : Agent n) :=
  if p ∉ K then I.cappedTrials B (insert p K) p else 1

private def vector (B : Agent n → ℕ) (K : Finset (Agent n)) (X : History n)
    (hx : X ∈ (I.prefixes B).filter (fun Y => I.inactive B Y = K)) :
    ∀ p, Fin (I.extent B K p) := by
  intro p
  by_cases hp : p ∉ K
  · refine ⟨pointers X p,?_⟩
    rw [extent,if_pos hp]
    obtain ⟨hr,hh⟩ := mem_filter.mp hx
    exact (I.mem_prefixes.mp hr).active_lt hh hp
  · exact ⟨0,by simp [extent,hp]⟩

private theorem vector_val {p : Agent n}
    (hx : X ∈ (I.prefixes B).filter (fun Y => I.inactive B Y = K)) :
    (I.vector B K X hx p).val = if p ∉ K then pointers X p else 0 := by
  unfold vector
  split <;> rfl

theorem inactive_formula (B : Agent n → ℕ) (K : Finset (Agent n)) :
    ((I.prefixes B).filter (fun Y => I.inactive B Y = K)).card =
      ∏ p ∈ univ \ K, I.cappedTrials B (insert p K) p := by
  have hw : (∏ p ∈ univ \ K, I.cappedTrials B (insert p K) p) =
      (univ : Finset (∀ p, Fin (I.extent B K p))).card := by
    rw [card_univ,Fintype.card_pi]
    have hfilter : univ.filter (fun p => p ∉ K) = univ \ K := by ext; simp
    simp only [Fintype.card_fin,extent,← prod_filter,hfilter]
  rw [hw]
  apply card_bij (I.vector B K) (fun _ _ => mem_univ _)
  · intro X hx Y hy heq
    obtain ⟨hlx,hhx⟩ := mem_filter.mp hx
    obtain ⟨hly,hhy⟩ := mem_filter.mp hy
    apply (I.mem_prefixes.mp hlx).inj (I.mem_prefixes.mp hly) hhx hhy
    intro p hp
    have hxy := congrArg Fin.val (congrFun heq p)
    rwa [I.vector_val,I.vector_val,if_pos hp,if_pos hp] at hxy
  · intro v _
    let c : Agent n → ℕ := fun p => (v p).val
    have hc : ∀ p, p ∉ K → c p < I.cappedTrials B (insert p K) p := by
      intro p hp
      have hv : c p < I.extent B K p := (v p).isLt
      rwa [extent,if_pos hp] at hv
    obtain ⟨X,hr,hh,hX⟩ := I.prefix_exists hc
    have hx : X ∈ (I.prefixes B).filter (fun Y => I.inactive B Y = K) :=
      mem_filter.mpr ⟨I.mem_prefixes.mpr hr,hh⟩
    refine ⟨X,hx,?_⟩
    funext p
    apply Fin.ext
    rw [I.vector_val]
    by_cases h : p ∉ K
    · rw [if_pos h,hX p h]
    · have hv : c p < I.extent B K p := (v p).isLt
      rw [extent,if_neg h] at hv
      rw [if_neg h]
      change 0 = c p
      omega

theorem prefix_formula (B : Agent n → ℕ) :
    (I.prefixes B).card =
      ∑ K ∈ univ.powerset, ∏ p ∈ univ \ K, I.cappedTrials B (insert p K) p := by
  have h : Set.MapsTo (I.inactive B) (↑(I.prefixes B))
      (↑(univ : Finset (Agent n)).powerset) :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun K _ => I.inactive_formula B K

end StableMatching.Market
