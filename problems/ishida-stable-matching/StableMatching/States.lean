import StableMatching.Holding

/-!
The serial state in Ishida, §2 is the partial matching of currently
held offers and one proposal counter per proposer. The counters alone
recover the history. The held offers obey the usual local update rule.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f : Event n} {X Y : History n}

def pointers (X : History n) (p : Agent n) : ℕ :=
  (X.filter (fun f => f.1 = p)).card

def state (X : History n) : History n × (Agent n → ℕ) :=
  (I.held X, pointers X)

variable {I}

theorem pointers_step (hn : e ∉ X) (p : Agent n) :
    pointers (insert e X) p = pointers X p + if e.1 = p then 1 else 0 := by
  unfold pointers
  rw [filter_insert]
  split
  · rw [card_insert_of_not_mem (by simp [hn])]
  · simp

private theorem member_of_le (hx : I.Reach X) (hy : I.Reach Y)
    (he : e ∈ X) (hle : pointers X e.1 ≤ pointers Y e.1) : e ∈ Y := by
  by_contra hn
  let A := X.filter (fun f => f.1 = e.1)
  let B := Y.filter (fun f => f.1 = e.1)
  have sub : insert e B ⊆ A := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_filter.mpr ⟨he,rfl⟩
    obtain ⟨hfy,hp⟩ := mem_filter.mp hf
    rcases lt_trichotomy (I.ask f) (I.ask e) with h | h | h
    · exact mem_filter.mpr ⟨(hx.previous he f ⟨hp,h⟩).1,hp⟩
    · exact False.elim (hn (I.ask_inj hp h ▸ hfy))
    · exact False.elim (hn (hy.previous hfy e ⟨hp.symm,h⟩).1)
  have hc := card_le_card sub
  rw [card_insert_of_not_mem (by simp [B,hn])] at hc
  change A.card ≤ B.card at hle
  omega

theorem Reach.pointer_inj (hx : I.Reach X) (hy : I.Reach Y)
    (heq : pointers X = pointers Y) : X = Y := by
  apply Subset.antisymm
  · exact fun _ he => member_of_le hx hy he (by rw [heq])
  · exact fun _ he => member_of_le hy hx he (by rw [heq])

theorem state_count (I : Market n) :
    (I.states.image I.state).card = I.states.card := by
  apply card_image_of_injOn
  intro X hx Y hy heq
  exact Reach.pointer_inj (mem_filter.mp hx).2 (mem_filter.mp hy).2 (congrArg Prod.snd heq)

/-- The new offer is held exactly when no earlier offer beats it.
Any other offer is held exactly when it was held and the new one
does not beat it. This includes the case of unrelated receivers. -/
theorem held_step (hn : e ∉ X) :
    f ∈ I.held (insert e X) ↔
      (f = e ∧ ¬ I.Rejected X e) ∨ (f ∈ I.held X ∧ ¬ I.Beats e f) := by
  have hr : I.Rejected (insert e X) f ↔ I.Beats e f ∨ I.Rejected X f := by
    simp [Rejected]
  rw [mem_held,mem_insert,hr,mem_held]
  by_cases he : f = e
  · subst f
    simp [hn,Beats]
  · simp [he]
    tauto

end StableMatching.Market
