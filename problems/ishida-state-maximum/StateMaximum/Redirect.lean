import StateMaximum.CouponSampling

/-!
An exchange argument for the actual conditional sampling law. To
change one answer, redirect the current outcome to an outcome with
the same past. If that map can be reversed knowing the original
answer, each prescribed answer has at most a 1/D share when D
answers are available. An always available answer gets at least 1/h.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} [Fintype α] [Fintype β] {J : β → ℕ → α} {t D : ℕ}
  {U : β → Finset α} {set : β → α → β}

def Redirects (J : β → ℕ → α) (t : ℕ) (U : β → Finset α) (set : β → α → β) : Prop :=
  ∀ w r, r ∈ U w → Seen J t w (set w r) ∧ J (set w r) t = r ∧ set (set w r) (J w t) = w

omit [Fintype α] in
private theorem Redirects.count (he : Redirects J t U set)
    {S : Finset β} (hs : Known univ J t S) (r s : α) :
    ((S.filter (fun w => J w t = r)).filter (fun w => s ∈ U w)).card ≤
      (S.filter (fun w => J w t = s)).card := by
  apply card_le_card_of_injOn (fun w => set w s)
  · intro w hw
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    have hu := he w s ha
    exact mem_filter.mpr ⟨hs w (mem_filter.mp hw).1 _ (mem_univ _) hu.1,hu.2.1⟩
  · intro w hw v hv h
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    have hu := (he w s ha).2.2
    have hv' := (he v s hb).2.2
    dsimp only at h
    rw [(mem_filter.mp hw).2,h] at hu
    rw [(mem_filter.mp hv).2] at hv'
    exact hu.symm.trans hv'

omit [Fintype β] in
private theorem total_choices (S : Finset β) (U : β → Finset α) :
    (∑ s, (S.filter (fun w => s ∈ U w)).card) = ∑ w ∈ S, (U w).card := by
  calc
    _ = ∑ s, ∑ w ∈ S, if s ∈ U w then 1 else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      simp

omit [Fintype β] in
private theorem total_answers (S : Finset β) (J : β → ℕ → α) (t : ℕ) :
    (∑ s, (S.filter (fun w => J w t = s)).card) = S.card := by
  simpa using sum_fiberwise S (fun w => J w t) (fun _ => (1:ℕ))

theorem Redirects.upper (he : Redirects J t U set)
    (hu : ∀ w, D ≤ (U w).card) : Upper univ J D t := by
  intro S _ hs r
  let R := S.filter (fun w => J w t = r)
  calc
    _ = ∑ _w ∈ R, D := by simp [R,mul_comm]
    _ ≤ ∑ w ∈ R, (U w).card := sum_le_sum (fun _ _ => hu _)
    _ = ∑ s, (R.filter (fun w => s ∈ U w)).card := (total_choices R U).symm
    _ ≤ ∑ s, (S.filter (fun w => J w t = s)).card :=
      sum_le_sum (fun s _ => he.count hs r s)
    _ = _ := total_answers S J t

theorem Redirects.lower (he : Redirects J t U set)
    (hu : ∀ w, unseen (J w) t ⊆ U w) : Lower univ J (Fintype.card α) t := by
  intro S _ hs r hr
  calc
    S.card = ∑ s, (S.filter (fun w => J w t = s)).card := (total_answers S J t).symm
    _ ≤ ∑ _s : α, (S.filter (fun w => J w t = r)).card := by
      apply sum_le_sum
      intro s _
      refine le_trans (card_le_card ?_) (he.count hs s r)
      intro w hw
      exact mem_filter.mpr ⟨hw,hu w (hr w (mem_filter.mp hw).1)⟩
    _ = _ := by simp

end StateMaximum.Allocation
