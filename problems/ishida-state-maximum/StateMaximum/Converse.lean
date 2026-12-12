import StateMaximum.Protection

/-!
The stable-matching certificate is also necessary. In particular every
free counter vector is feasible precisely when one assignment protects
it. No rotation-poset or stable-lattice theorem is needed.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {X : History n} {H : Finset (Agent n)}
  {e : Event n} {c : Agent n → ℕ}

theorem Reach.mem_iff_position (hx : I.Reach X) :
    e ∈ X ↔ I.position e ≤ pointers X e.1 := by
  refine ⟨hx.position_le,?_⟩
  intro h
  by_contra hn
  let R := X.filter (fun f => f.1 = e.1)
  have hs : insert e.2 (R.image Prod.snd) ⊆
      univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e) := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact le_rfl
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hr
    obtain ⟨hfx,hp⟩ := mem_filter.mp hf
    rw [← hp,Prod.mk.eta]
    exact le_of_not_gt (fun hlt => hn (hx.previous hfx e ⟨hp.symm,hlt⟩).1)
  have he : e.2 ∉ R.image Prod.snd := by
    intro hm
    obtain ⟨f,hf,hfe⟩ := mem_image.mp hm
    obtain ⟨hfx,hp⟩ := mem_filter.mp hf
    exact hn ((Prod.ext hp hfe : f = e) ▸ hfx)
  have inj : Set.InjOn Prod.snd (↑R : Set (Event n)) := by
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  have hc := card_le_card hs
  rw [card_insert_of_not_mem he,card_image_of_injOn inj] at hc
  exact (not_lt_of_ge h) hc

theorem Reach.protects (hx : I.Reach X) (hh : I.holders X = H)
    (hc : ∀ p, p ∉ H → pointers X p = c p) : ∃ μ, I.Protects H μ c := by
  have assign : ∀ p : Agent n, ∃ r : Agent n, p ∈ H → (p,r) ∈ I.held X := by
    intro p
    by_cases hp : p ∈ H
    · rw [← hh] at hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact ⟨e.2,fun _ => he⟩
    · exact ⟨p,fun h => False.elim (hp h)⟩
  choose μ hm using assign
  refine ⟨μ,?_⟩
  intro p r hp
  have he : (p,r) ∈ X := by
    rw [Permitted] at hp
    change (if p ∈ H then I.ask (p,r) ≤ I.ask (p,μ p) else I.position (p,r) ≤ c p) at hp
    split at hp
    · rename_i h
      have hx' := held_subset (hm p h)
      rcases lt_or_eq_of_le hp with hlt | heq
      · exact (hx.previous hx' (p,r) ⟨rfl,hlt⟩).1
      · rw [I.ask_inj (e := (p,r)) (f := (p,μ p)) rfl heq]
        exact hx'
    · rename_i h
      exact hx.mem_iff_position.mpr (by simpa [hc p h] using hp)
  constructor
  · obtain ⟨f,hf,hfr⟩ := I.best_at he
    have hfH : f.1 ∈ H := by rw [← hh]; exact mem_image_of_mem _ hf
    have heq := hx.held_row (hm f.1 hfH) hf rfl
    exact ⟨f.1,hfH,(congrArg Prod.snd heq).trans hfr⟩
  · intro q hq hqr
    subst r
    exact le_of_not_gt (fun hlt => (mem_held.mp (hm q hq)).2 ⟨(p,μ q),he,rfl,hlt⟩)

theorem protects_iff :
    (∃ μ, I.Protects H μ c) ↔ ∀ p, p ∉ H → c p < I.trials (insert p H) p := by
  constructor
  · rintro ⟨μ,hμ⟩
    exact hμ.dimensions
  · intro h
    obtain ⟨X,hx,hh,hc⟩ := I.grid_exists h
    exact hx.protects hh hc

end StableMatching.Market
