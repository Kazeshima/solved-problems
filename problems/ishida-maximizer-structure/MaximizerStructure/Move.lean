import StateMaximum.Capped

/-!
Insert an unused offer g immediately before the final offer f of
the same proposer. Put g last in its column. The scores of all other
offers preserve their previous pairwise comparisons.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f g a b : Event n} {T X Y : History n}

/-- Insert g just before f and make g least preferred in its column. -/
def insertOffer (f g : Event n) : Market n where
  ask a := if a = g then 2 * I.ask f else 2 * I.ask a + 1
  keep a := if a = g then 0 else I.keep a + 1
  ask_inj := by
    intro a b h k
    split_ifs at k with ha hb hb
    · exact ha.trans hb.symm
    · omega
    · omega
    · exact I.ask_inj h (by omega)
  keep_inj := by
    intro a b h k
    by_cases ha : a = g
    · subst a
      by_cases hb : b = g
      · exact hb.symm
      · simp [hb] at k
    by_cases hb : b = g
    · subst b
      simp [ha] at k
    exact I.keep_inj h (by simpa [ha,hb] using k)

/-- A possible next step which would lose an enabling rejection if f
were deleted from a history that has not addressed t. -/
def EssentialBefore (f : Event n) (t : Agent n) : Prop :=
  ∃ X x, I.Reach X ∧ t ∉ X.image Prod.snd ∧ x ∉ X ∧
    I.Ready X x ∧ ¬ I.Ready (X.erase f) x

/-- All the local hypotheses for moving one offer. -/
structure Move (T : History n) (f g : Event n) : Prop where
  stop : I.Terminal T
  win : f ∈ I.held T
  absent : g ∉ T
  same : g.1 = f.1

variable {I}

namespace Move

variable (m : I.Move T f g)
include m

theorem ne : f ≠ g := fun eq => m.absent (eq ▸ held_subset m.win)

theorem diff : f.2 ≠ g.2 := fun h => m.ne (Prod.ext m.same.symm h)

theorem before (ha : a ∈ T) (h : a.1 = f.1) : I.ask a ≤ I.ask f := by
  by_contra! hlt
  exact (mem_held.mp m.win).2 (m.stop.reach.previous ha f ⟨h.symm,hlt⟩).2

theorem beats (ha : a ∈ T) (hb : b ∈ T) (h : I.Beats a b) :
    (I.insertOffer f g).Beats a b := by
  have h1 : a ≠ g := fun eq => m.absent (eq ▸ ha)
  have h2 : b ≠ g := fun eq => m.absent (eq ▸ hb)
  refine ⟨h.1,?_⟩
  simpa only [insertOffer,if_neg h1,if_neg h2,Nat.add_lt_add_iff_right] using h.2

theorem beats_inserted (ha : a ∈ T) (h : a.2 = g.2) :
    (I.insertOffer f g).Beats a g := by
  have hn : a ≠ g := fun eq => m.absent (eq ▸ ha)
  exact ⟨h,by simp [insertOffer, hn]⟩

def shadow (f g a : Event n) : Event n := if a = f then g else a

/-- The predecessors in the new list of the shadow of an old
offer are exactly the old predecessors, at all ranks attained in T. -/
theorem earlier_shadow (he : e ∈ T) :
    (I.insertOffer f g).Earlier a (shadow f g e) ↔ I.Earlier a e := by
  have hen : e ≠ g := fun eq => m.absent (eq ▸ he)
  by_cases hag : a = g
  · subst a
    have h : ¬ I.Earlier g e :=
      fun h => m.absent (m.stop.reach.previous he g h).1
    rw [iff_false_intro h,iff_false]
    rintro ⟨hrow,hlt⟩
    by_cases hef : e = f
    · simp [shadow,hef] at hlt
    · simp only [shadow,if_neg hef] at hrow hlt
      have hrow' := hrow.symm.trans m.same
      have := (m.before he hrow').lt_of_ne (fun h => hef (I.ask_inj hrow' h))
      simp [insertOffer,hen] at hlt
      omega
  · by_cases hef : e = f
    · subst e
      simp only [Earlier,shadow,insertOffer,if_neg hag,m.same,↓reduceIte]
      exact and_congr_right (fun _ => by omega)
    · simp only [Earlier,shadow,if_neg hef,insertOffer,if_neg hag,if_neg hen]
      exact and_congr_right (fun _ => by omega)

theorem earlier_win :
    (I.insertOffer f g).Earlier a f ↔ a = g ∨ I.Earlier a f := by
  by_cases hag : a = g
  · subst a
    simp [Earlier,insertOffer,m.ne,m.same]
  · simp only [Earlier,insertOffer,if_neg m.ne,if_neg hag,hag,false_or,↓reduceIte]
    exact and_congr_right (fun _ => by omega)

end Move
end StableMatching.Market
