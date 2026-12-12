import SemiBaxter.Tags

/-! What survives strictly to the left of the newly inserted letter? -/

noncomputable section
namespace SemiBaxter
open Classical Family

variable {p l r : Word} {x z : ℕ}

theorem prefixA (p l r : Word) (z : ℕ) (h : Extreme A z (p ++ l)) :
    tags A p l (z :: r) = List.replicate ((tags A p l r).count true) true := by
  induction l generalizing p with
  | nil => simp [tags]
  | cons x l ih =>
    rw [tags, tags, ih (p ++ [x]) (by simpa using h)]
    by_cases hm : marked A p x (l ++ r)
    · rw [tag_marked hm, tag_marked (show marked A p x (l ++ z :: r) from hm)]
      simp [List.replicate_succ]
    · have hnot : ¬ active A p x (l ++ z :: r) := by
        change ¬ ∀ a ∈ p, a ≤ x at hm
        push_neg at hm
        obtain ⟨a,ha,hxa⟩ := hm
        exact fun act => act ⟨a,ha,z,by simp,hxa,h a (List.mem_append_left _ ha)⟩
      simp only [tag, if_neg hnot, if_neg hm, List.nil_append]
      split <;> simp

/-- A segment contains a marked entry iff it has a letter no greater than
anything in the external suffix. -/
theorem has_mark (p l r : Word) :
    true ∈ tags B p l r ↔ ∃ a ∈ l, ∀ b ∈ r, a ≤ b := by
  induction l generalizing p with
  | nil => simp [tags]
  | cons x l ih =>
    rw [tags, List.mem_append, true_tag, ih]
    constructor
    · rintro (h | ⟨a,ha,h⟩)
      · exact ⟨x,by simp,fun b hb => h b (List.mem_append_right _ hb)⟩
      · exact ⟨a,.tail _ ha,h⟩
    · rintro ⟨a,ha,h⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases hx : ∀ b ∈ l, a ≤ b
        · left
          intro b hb
          exact (List.mem_append.mp hb).elim (hx b) (h b)
        · push_neg at hx
          obtain ⟨b,hb,hb'⟩ := hx
          exact .inr ⟨b,hb,fun c hc => le_trans hb'.le (h c hc)⟩
      · exact .inr ⟨a,ha,h⟩

theorem surviveB (hd : (x :: l).Disjoint r) (hz : Extreme B z (l ++ r)) :
    active B p x (l ++ z :: r) ↔
      active B p x (l ++ r) ∧ true ∈ tags B p (x :: l) r := by
  rw [has_mark]
  constructor
  · intro hn
    constructor
    · rintro ⟨a,b,hab,h1,h2⟩
      exact hn ⟨a,b,subpair_insert.mpr (.inl hab),h1,h2⟩
    · refine ⟨x,by simp,?_⟩
      intro b hb
      by_contra! hbx
      exact hn ⟨z,b,subpair_insert.mpr (.inr (.inr ⟨rfl,hb⟩)),
        hz b (List.mem_append_right _ hb),hbx⟩
  · rintro ⟨h,⟨c,hc,hc'⟩⟩ ⟨a,b,hab,h1,h2⟩
    rcases subpair_insert.mp hab with h0 | ⟨ha,rfl⟩ | ⟨rfl,hb⟩
    · exact h ⟨a,b,h0,h1,h2⟩
    · exact Nat.lt_asymm h1 (hz a (List.mem_append_left _ ha))
    · have hcb : c < b := lt_of_le_of_ne (hc' b hb) (fun he => hd hc (he.symm ▸ hb))
      rcases List.mem_cons.mp hc with he | hc
      · omega
      · exact h ⟨c,b,subpair_split.mpr (.inr (.inl ⟨hc,hb⟩)),hcb,h2⟩

theorem tag_prefixB (hd : (x :: l).Disjoint r)
    (hz : Extreme B z (x :: l ++ r)) :
    tag B p x (l ++ z :: r) =
      if active B p x (l ++ r) ∧ true ∈ tags B p (x :: l) r then [false] else [] := by
  have hn : ¬ marked B p x (l ++ z :: r) := by
    intro hm
    exact (Nat.not_le.mpr (hz x (by simp))) (hm z (by simp))
  rw [tag, if_neg hn, surviveB hd (by simpa using (extreme_cons.mp hz).2)]
  split <;> simp_all

end SemiBaxter
