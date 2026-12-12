import StateMaximum.Sharp
import StateMaximum.Balance

/-!
Project the uniform fixed-block estimate back to unrestricted
markets. One of the long rows specifies h-k occupied receivers,
so there are at most n * choose(n,k) possible leading blocks.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n h k g b K M u : ℕ} (I : Market n) {H W : Finset (Agent n)} {p : Agent n}

def initialRows (p : Agent n) (k : ℕ) :=
  univ.filter (fun r : Agent n => I.position (p,r) ≤ k)

theorem initialRows_card (p : Agent n) (hk : k ≤ n) : (I.initialRows p k).card = k := by
  apply le_antisymm
  · by_cases hn : (I.initialRows p k).Nonempty
    · obtain ⟨r,hr,hmax⟩ := exists_max_image (I.initialRows p k) (fun w => I.ask (p,w)) hn
      have hrk : I.position (p,r) ≤ k := (mem_filter.mp hr).2
      exact le_trans (card_le_card (fun w hw => mem_filter.mpr
        ⟨mem_univ _,hmax w hw⟩)) hrk
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
  · calc
      _ = (range k).card := (card_range k).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun i => I.target i p)
        · intro i hi
          have h := mem_range.mp hi
          exact mem_filter.mpr ⟨mem_univ _,by rw [I.target_position _ (h.trans_le hk)]; exact h⟩
        · intro i hi j hj he
          have h1 := I.target_position p ((mem_range.mp hi).trans_le hk)
          have h2 := I.target_position p ((mem_range.mp hj).trans_le hk)
          change I.target i p = I.target j p at he
          rw [he,h2] at h1
          omega

def blockCandidates (h k : ℕ) :=
  (univ : Finset (Agent n)).biUnion fun p =>
    (powersetCard k univ).image (fun T => I.initialRows p (h-k) ∪ T)

theorem blockCandidates_card (h k : ℕ) :
    (I.blockCandidates h k).card ≤ n * n.choose k := by
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _p : Agent n, (powersetCard k (univ : Finset (Agent n))).card :=
      sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp [card_powersetCard]

theorem blockCandidates_mem (hh : H.card = h) (hk : k ≤ h)
    (hp : p ∈ I.frontier (h-k) H \ H) :
    (I.run H).image Prod.snd ∈ I.blockCandidates h k := by
  let W := (I.run H).image Prod.snd
  let R := I.initialRows p (h-k)
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  have he : h-k < I.trials (insert p H) p := I.mem_frontier.mp hm
  let c := fun p => I.trials (insert p H) p - 1
  have hc : ∀ p, p ∉ H → c p < I.trials (insert p H) p :=
    fun p _ => Nat.sub_lt (I.trials_pos (mem_insert_self p H)) Nat.one_pos
  obtain ⟨X,hx,hX,hc'⟩ := I.grid_exists hc
  have hsub : R ⊆ W := by
    intro r hr
    have hr' : I.position (p,r) ≤ h-k := (mem_filter.mp hr).2
    have hf : (p,r) ∈ X := by
      apply hx.mem_iff_position.mpr
      change I.position (p,r) ≤ pointers X p
      rw [hc' p hn]
      unfold c
      omega
    unfold W
    rw [← hx.occupied hX]
    exact mem_image_of_mem _ hf
  have hhn : h ≤ n := by rw [← hh]; simpa using card_le_univ H
  have hw : W.card = h := (I.addressed_card H).trans hh
  refine mem_biUnion.mpr ⟨p,mem_univ _,mem_image.mpr
    ⟨W \ R,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,union_sdiff_of_subset hsub⟩⟩
  have hrc : R.card = h-k := I.initialRows_card p (by omega)
  rw [card_sdiff hsub,hw,hrc]
  omega

/-- Finite large-grid estimate in the original market. No common
leading block is assumed in this statement. -/
theorem large_bound (m : ℕ → ℕ)
    (hk : k ≤ K) (hn : k ≤ h) (hg : g ≤ n) (hb : 0 < b)
    (hm : 0 < M) (hs : n ≤ M*h)
    (hr : ∀ i < k, M ≤ m (i+1) * 2^(5+(K-i)))
    (hu : u + (∑ i ∈ range k, (h+h) * m (i+1)) ≤ b) :
    (I.largeSets h k b).card * u.choose g ≤
      (n * n.choose k) * ((n+1)*n.choose h * M^g * 2^(11*(g*2^K))) := by
  let F := (I.blockCandidates h k).filter (fun W => W.card = h)
  let E := fun W => (I.front W).largeSets h k b
  have hsub : I.largeSets h k b ⊆ F.biUnion E := by
    intro H hH
    obtain ⟨hc,hl⟩ := mem_filter.mp hH
    have hh := (mem_powersetCard.mp hc).2
    let W := (I.run H).image Prod.snd
    obtain ⟨p,hp⟩ := card_pos.mp (hb.trans_le hl)
    have hw : W.card = h := (I.addressed_card H).trans hh
    exact mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨I.blockCandidates_mem hh hn hp,hw⟩,
      mem_filter.mpr ⟨hc,hl.trans (card_le_card (I.front_frontier rfl _))⟩⟩
  let R := (n+1)*n.choose h * M^g * 2^(11*(g*2^K))
  calc
    _ ≤ (∑ W ∈ F, (E W).card) * u.choose g :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _W ∈ F, R := by
      rw [sum_mul]
      apply sum_le_sum
      intro W hw
      have he := (mem_filter.mp hw).2
      have hl := (I.front_initial W).large_bound (g := g) (u := u) (b := b) m hk (by rw [he]; exact hn) hg hm
        (by rw [he]; exact hs) hr (by rw [he]; exact hu)
      rw [he] at hl
      exact hl
    _ = F.card * R := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (I.blockCandidates_card h k))

end StableMatching.Market
