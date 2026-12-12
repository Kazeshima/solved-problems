import EightRows.Assignment
import EightRows.Dominance

/-!
Visible words alone give a finite rank envelope. A choice consists
of an injective assignment and a designated one-offer receiver. Take
the best rank independently at every assigned slot and use all choices
in the two objectives. These definitions deliberately use a literal
finite search, before quotienting by the symmetries in the programs.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {S : Finset (Agent n)} {p r : Agent n}

/-- The entries recorded before the first offer outside a named set.
A zero means that the receiver does not occur in that prefix. -/
structure Words (n : ℕ) where
  named : Finset (Agent n)
  width : Agent n → ℕ
  seen : Agent n → Agent n → ℕ

namespace Words

structure Reads (V : Words n) (I : Market n) : Prop where
  known : ∀ p, Slots.PrefixKnown I V.named p (V.width p)
  read : ∀ p r, V.seen p r =
    if I.position (p,r) ≤ V.width p then I.position (p,r) else 0

/-- Every named set yields a valid visible input. -/
theorem exists_words (I : Market n) (W : Finset (Agent n)) :
    ∃ V : Words n, V.named = W ∧ V.Reads I := by
  choose len _ h using Slots.known_exists I W
  exact ⟨⟨W,len,fun p r => if I.position (p,r) ≤ len p then I.position (p,r) else 0⟩,
    rfl, h, fun _ _ => rfl⟩

abbrev Choice (n : ℕ) := (Agent n → Agent n) × Agent n

variable {V : Words n} {D : Choice n}

def used (S : Finset (Agent n)) (D : Choice n) := S.image D.1

def allows (V : Words n) (S : Finset (Agent n)) (D : Choice n) (p : Agent n) (q : ℕ) :=
  0 < q ∧ (D.1 p ≠ D.2 → q ≤ S.card - 1) ∧
  (∀ r, 0 < V.seen p r → V.seen p r ≤ q → r ∈ used S D ∧ (r = D.2 → D.1 p = D.2)) ∧
  (if 0 < V.seen p (D.1 p) then q = V.seen p (D.1 p)
   else if D.1 p ∈ V.named then V.width p + 2 ≤ q else V.width p + 1 ≤ q) ∧
  (V.width p + 2 ≤ q → ∃ r ∈ (used S D).erase D.2 \ V.named, r ≠ D.1 p)

def options (V : Words n) (S : Finset (Agent n)) (D : Choice n) (p : Agent n) :=
  (range (S.card+1)).filter (V.allows S D p)

def best (V : Words n) (S : Finset (Agent n)) (D : Choice n) (p : Agent n) :=
  (V.options S D p).sup id

def accepted (V : Words n) (S : Finset (Agent n)) (D : Choice n) :=
  Set.InjOn D.1 (↑S) ∧ D.2 ∈ used S D ∧ ∀ p ∈ S, (V.options S D p).Nonempty

@[irreducible] def profiles (V : Words n) (S : Finset (Agent n)) : Finset (Agent n → ℕ) :=
  (univ.filter (V.accepted S)).image (V.best S)

theorem Reads.visible (hv : V.Reads I) (h : 0 < V.seen p r) :
    V.seen p r = I.position (p,r) := by
  by_cases hx : I.position (p,r) ≤ V.width p
  · rw [hv.read,if_pos hx]
  · rw [hv.read,if_neg hx] at h
    omega

theorem Reads.offered (hv : V.Reads I) (T : I.Slots S) (hp : p ∈ S) :
    I.trials S p ∈ V.options S (T.dest,T.last) p := by
  have ht := T.held_rank hp
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (I.trials_le S p)),
    I.trials_pos hp, T.other_rank, ?_, ?_, T.past_gap hp (hv.known p)⟩
  · intro r hr hr'
    exact T.addressed ((hv.visible hr).symm.le.trans hr')
  · change (if 0 < V.seen p (T.dest p) then I.trials S p = V.seen p (T.dest p)
      else if T.dest p ∈ V.named then V.width p + 2 ≤ I.trials S p
      else V.width p + 1 ≤ I.trials S p)
    split
    · rename_i h
      rw [hv.visible h,ht]
    · rename_i h
      split
      · rename_i hm
        rcases T.named_rank hp (hv.known p) hm with hc | hc
        · rw [hv.read,← ht,if_pos hc] at h
          exact (h (I.trials_pos hp)).elim
        · exact hc
      · exact T.outside_rank hp (hv.known p) (by assumption)

/-- The true trial vector is dominated by the largest ranks for the
actual assignment. The family of candidates depends only on the words. -/
theorem Reads.cover (hv : V.Reads I) (hs : S.Nonempty) :
    ∃ v ∈ V.profiles S, RankDominates S (I.trials S) v := by
  obtain ⟨T⟩ := I.slots_exist hs
  have ha : V.accepted S (T.dest,T.last) :=
    ⟨T.injective,T.used,fun _ hp => ⟨_,hv.offered T hp⟩⟩
  unfold profiles
  refine ⟨_,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,
    id, fun _ hp => hp, fun _ _ _ _ h => h, ?_⟩
  intro p hp
  exact le_sup (f := id) (hv.offered T hp)

end Words
end StableMatching.Market
