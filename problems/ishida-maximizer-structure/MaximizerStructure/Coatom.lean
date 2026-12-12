import MaximizerStructure.Worst
import MaximizerStructure.Bounds

/-!
The penultimate occupancy layer is the sum of the terminal
ranks. If all first choices coincide, one rank equals one. This
already gives the exact maximum at size three.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {S : Finset (Agent n)} {p : Agent n} {t : Agent n}

theorem penultimate (hn : 0 < n) :
    (I.occupancy (n-1)).card = ∑ p, I.trials univ p := by
  let f := fun p : Agent n => (univ : Finset (Agent n)).erase p
  have hi : Function.Injective f := by
    intro p q he
    by_contra hn
    have hm : p ∈ f q := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [← he] at hm
    exact (mem_erase.mp hm).1 rfl
  have he : powersetCard (n-1) (univ : Finset (Agent n)) = univ.image f := by
    symm
    apply eq_of_subset_of_card_le
    · intro A h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,by simp [f,card_erase_of_mem]⟩
    · rw [card_powersetCard,card_image_of_injective _ hi,card_univ,Fintype.card_fin,
        Nat.choose_symm (by omega : 1 ≤ n),Nat.choose_one_right]
  rw [I.occupancy_formula,he,sum_image hi.injOn]
  apply sum_congr rfl
  intro p _
  have hs : (univ : Finset (Agent n)) \ f p = {p} := by ext; simp [f]
  rw [hs,prod_singleton]
  simp [f]

theorem target_first (p : Agent n) : (p,I.target 0 p) ∈ I.first :=
  first_iff_position.mpr (I.target_position p (Nat.zero_lt_of_lt p.isLt))

theorem target_run {k : ℕ} (hk : k < I.trials S p) :
    (p,I.target k p) ∈ I.run S := by
  have hlt : k < n := by
    have hs := card_le_univ S
    rw [Fintype.card_fin] at hs
    exact lt_of_lt_of_le hk ((I.trials_le S p).trans hs)
  apply (I.run_stopped _).reach.mem_iff_position.mpr
  rw [I.target_position _ hlt]
  exact hk

theorem run_first (hp : p ∈ S) : (p,I.target 0 p) ∈ I.run S :=
  I.target_run (S := S) (p := p) (I.trials_pos hp)

theorem one_rank (hs : S.Nonempty) (hc : ∀ p ∈ S, I.target 0 p = t) :
    ∃ p ∈ S, I.trials S p = 1 := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨e,he,het⟩ := I.best_at (I.run_first hq)
  have he' : e.1 ∈ S := by
    rw [← I.run_holders S]
    exact mem_image_of_mem _ he
  have hp : (e.1,I.target 0 e.1) = e := Prod.ext rfl
    ((hc _ he').trans ((hc _ hq).symm.trans het.symm))
  refine ⟨e.1,he',?_⟩
  unfold trials
  rw [(I.run_stopped S).reach.held_position he]
  exact first_iff_position.mp (hp ▸ I.target_first _)

theorem rank_cap (hs : S.card = 3) (hp : p ∈ S) (hr : I.trials S p = 1) :
    (∑ q ∈ S, I.trials S q) ≤ 6 := by
  by_cases hx : ∃ q ∈ S, I.trials S q = 3
  · obtain ⟨q,hq,h3⟩ := hx
    have hne : p ≠ q := by intro h; rw [h,h3] at hr; contradiction
    have hqp : q ∈ S.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
    have hle : (∑ i ∈ (S.erase p).erase q, I.trials S i) ≤
        ∑ _ ∈ (S.erase p).erase q, 2 := by
      apply sum_le_sum
      intro i hi
      have h := I.trials_le S i
      by_contra! h2
      have he := I.trials_unique (S := S) (by omega)
        (p := i) (q := q) (by omega) (by omega)
      exact (mem_erase.mp hi).1 he
    rw [← add_sum_erase _ _ hp,← add_sum_erase _ _ hqp]
    simp [card_erase_of_mem hqp,card_erase_of_mem hp,hs] at hle
    omega
  · have hle : (∑ i ∈ S, I.trials S i) ≤ ∑ _ ∈ S, 2 := by
      apply sum_le_sum
      intro i hi
      have h := I.trials_le S i
      have hn : I.trials S i ≠ 3 := fun he => hx ⟨i,hi,he⟩
      omega
    simpa [hs] using hle

theorem low_subset : I.occupancy 0 ∪ I.occupancy 1 ⊆ I.first.powerset := by
  intro X hx
  have hu : I.Reach X ∧ (I.holders X).card ≤ 1 := by
    rcases mem_union.mp hx with hx | hx <;>
      exact ⟨mem_states.mp (mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2]⟩
  apply mem_powerset.mpr
  intro e he
  exact first_iff_position.mpr (le_antisymm
    (((hu.1.position_le he).trans (hu.1.pointers_le e.1)).trans hu.2) (I.position_pos e))

theorem low_card :
    (I.occupancy 0 ∪ I.occupancy 1).card =
      (I.occupancy 0).card + (I.occupancy 1).card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro X hx hy
  exact Nat.zero_ne_one ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem exact_three_upper (A : Market 3) : A.states.card ≤ 15 := by
  have hl := A.at_most_one
  have h2 : 1 * (A.occupancy 2).card ≤ 7 := A.occupancy_moment 2
  have h3 : (A.occupancy 3).card ≤ 1 := A.occupancy_upper 3
  rw [A.occupancy_sum]
  norm_num [sum_range_succ]
  by_cases h : A.first ∈ A.occupancy 0 ∪ A.occupancy 1
  · have hu : A.Reach A.first ∧ (A.holders A.first).card ≤ 1 := by
      rcases mem_union.mp h with h | h <;>
        exact ⟨mem_states.mp (mem_filter.mp h).1,by simp [(mem_filter.mp h).2]⟩
    have hu' := hu.2
    rw [hu.1.holders_card] at hu'
    have hc : ∀ p ∈ (univ : Finset (Agent 3)), A.target 0 p = A.target 0 0 := by
      intro p _
      exact card_le_one.mp hu' _ (mem_image_of_mem Prod.snd (A.target_first p))
        _ (mem_image_of_mem Prod.snd (A.target_first 0))
    obtain ⟨p,hp,hr⟩ := A.one_rank univ_nonempty hc
    have hh := A.rank_cap (by simp) hp hr
    have hh' : (A.occupancy 2).card ≤ 6 := (A.penultimate (by decide)).trans_le hh
    omega
  · have hs : A.occupancy 0 ∪ A.occupancy 1 ⊂ A.first.powerset :=
      ⟨A.low_subset,fun ha => h (ha (mem_powerset.mpr Subset.rfl))⟩
    have hlt := card_lt_card hs
    rw [A.low_card,card_powerset] at hlt
    simp at hlt
    omega

end StableMatching.Market
