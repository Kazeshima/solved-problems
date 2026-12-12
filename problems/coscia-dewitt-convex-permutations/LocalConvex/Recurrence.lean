import Mathlib.Tactic.Tauto
import LocalConvex.Count

/-! A two-child decomposition, with exact conditions for each child. -/
namespace LocalConvex
open List Cap
open scoped Classical
noncomputable section

variable {k n : ℕ} {t u v : Cap} {p q : List ℕ}

theorem left_child (h : IsPerm k (n+2) p) (e : Start p) (ht : t.pass 1) :
    enter p ∈ oriented k (n+2) t u v ↔ p ∈ oriented k (n+1) t.down (bound k) v.up := by
  have hn : 2 ≤ p.length := by rw [h.length]; omega
  rw [mem_oriented, mem_oriented, enter_spec h,
      enter_s hn, enter_d, start_front e, enter_e hn, pass_succ ht, pass_pred]
  have hs : Start (enter p) := ⟨_,rfl⟩
  have hu := pass_zero u
  change _ ↔ _ ∧ _ ∧ _ ∧ D p ≤ k ∧ _
  tauto

theorem right_child (h : IsPerm k (n+2) p) (e : Start p) (ht : t.pass 1) :
    turn p ∈ oriented k (n+2) t u v ↔ p ∈ oriented k (n+1) u v (bound (k+1)) := by
  have hn : 2 ≤ p.length := by rw [h.length]; omega
  rw [mem_oriented, mem_oriented, turn_spec h,
      turn_s hn e, turn_d, turn_e hn]
  have hs : Start (turn p) := ⟨_,rfl⟩
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ E p ≤ k+1
  tauto

theorem cards_step (hk : k ≤ 2) (n : ℕ) (u v : Cap) (ht : t.pass 1) :
    cards k (n+2) t u v =
      cards k (n+1) t.down (bound k) v.up + cards k (n+1) u v (bound (k+1)) := by
  let L := oriented k (n+1) t.down (bound k) v.up
  let R := oriented k (n+1) u v (bound (k+1))
  have hu : oriented k (n+2) t u v = L.image enter ∪ R.image turn := by
    ext q
    rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hq,he,_⟩ := mem_oriented.mp h
      obtain ⟨p,hp,rfl⟩ := peel hq he
      rcases ends hk hp with e | e
      · exact .inl ⟨p,(left_child hp e ht).mp h,rfl⟩
      · have ht' : turn p.reverse = enter p := by simp [turn]
        exact .inr ⟨p.reverse,(right_child hp.rev e ht).mp (ht'.symm ▸ h),ht'⟩
    · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
      · obtain ⟨a,b,_⟩ := mem_oriented.mp hp
        exact (left_child a b ht).mpr hp
      · obtain ⟨a,b,_⟩ := mem_oriented.mp hp
        exact (right_child a b ht).mpr hp
  have hd : Disjoint (L.image enter) (R.image turn) := by
    rw [Finset.disjoint_left]
    intro q h₁ h₂
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h₂
    obtain ⟨a,b,_⟩ := mem_oriented.mp hr
    exact ends_exclusive a b (enter_injective he ▸ (mem_oriented.mp hp).2.1)
  rw [cards, hu, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ enter_injective,
      Finset.card_image_of_injective _ turn_injective]
  rfl

end
end LocalConvex
