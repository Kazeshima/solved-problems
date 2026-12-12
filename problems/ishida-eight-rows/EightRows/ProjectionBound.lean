import EightRows.Lifts

/-!
Bound one summand of the projection argument. At a fixed inactive
set and fixed returning rows, multiply the projected grid width by
the maximal number of extensions of a single projected history.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {B : Agent n → ℕ}
  {W K J Xrows : Finset (Agent n)} {C : Finset (Finset (Agent n))}
  {Y : History n} {colour : Agent n → Agent n} {F : Finset (History n)}

def extensionBudget (I : Market n) (W K J : Finset (Agent n)) (colour : Agent n → Agent n)
    (Y : History n) :=
  if h : J.Nonempty then
    2^(I.optionalRows W K J colour Y (colour h.choose)).card - 1
  else
    1 + ∑ c ∈ univ \ W, (2^(I.optionalRows W K J colour Y c).card - 1)

theorem lifts_bound (hf : ∀ X ∈ F, I.Lift W K J colour Y X) :
    F.card ≤ I.extensionBudget W K J colour Y := by
  unfold extensionBudget
  split
  · rename_i h
    exact lifts_returning hf h.choose_spec
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h] at hf ⊢
    exact lifts_plain hf

theorem simple_width (G : Finset (Agent n))
    (hcap : ∀ p ∉ K, B p ≤ if p ∈ Xrows then 2 else 1) :
    I.volume B K G ≤ 2^((G \ K) ∩ Xrows).card := by
  calc
    _ ≤ ∏ p ∈ G \ K, (if p ∈ Xrows then 2 else 1 : ℕ) :=
      prod_le_prod (fun _ _ => Nat.zero_le _)
        fun p hp => (I.capped_le B (insert p K) p).trans (hcap _ (mem_sdiff.mp hp).2)
    _ = _ := by
      rw [← prod_filter,prod_const]
      congr 2

/-- Each projected history has definite holders. A uniform bound M on
the extension budget for those holders is enough, even when the proof of M
maximizes independently over prospective holder pairs. -/
theorem projection_bound {M : ℕ}
    (hb : ∀ p, 0 < B p) (hcap : ∀ p ∉ K, B p ≤ if p ∈ Xrows then 2 else 1)
    (hd : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) (hc : C.biUnion id = univ)
    (hproject : ∀ X ∈ F, (I.front W).PrefixRun B (inside W X) ∧
        (I.front W).inactive B (inside W X) = K ∧ represented C (inside W X))
    (hlift : ∀ X ∈ F, I.Lift W K J colour (inside W X) X)
    (hbest : ∀ X ∈ F, I.extensionBudget W K J colour (inside W X) ≤ M) :
    F.card ≤ (∏ G ∈ C, (2^((G \ K) ∩ Xrows).card - avoid K G)) * M := by
  let T := ((I.front W).prefixes B).filter
    (fun Y => (I.front W).inactive B Y = K ∧ represented C Y)
  have hm : Set.MapsTo (inside W) (↑F) (↑T) := by
    intro X hX
    obtain ⟨hp,hr⟩ := hproject X hX
    exact mem_filter.mpr ⟨(I.front W).mem_prefixes.mpr hp,hr⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _Y ∈ T, M := by
      apply sum_le_sum
      intro Y _
      let D := F.filter fun X => inside W X = Y
      rcases D.eq_empty_or_nonempty with h | ⟨X,hX⟩
      · change D.card ≤ M
        simp [h]
      have hd' : ∀ Z ∈ D, I.Lift W K J colour Y Z := by
        intro Z hZ
        obtain ⟨hZ,h⟩ := mem_filter.mp hZ
        exact h ▸ hlift Z hZ
      obtain ⟨hX,h⟩ := mem_filter.mp hX
      exact (lifts_bound hd').trans (h ▸ hbest X hX)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      apply Nat.mul_le_mul_right
      unfold T
      rw [(I.front W).represented_formula B K C hb hd hc]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro G _
      exact Nat.sub_le_sub_right (simple_width G hcap) _

end StableMatching.Market
