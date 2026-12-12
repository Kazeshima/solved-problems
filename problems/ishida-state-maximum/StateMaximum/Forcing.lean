import StateMaximum.Collisions
import StateMaximum.Paths

/-!
Insert the rows in a trace into a larger restriction S. Every root
is forced beyond the leading block. Notice that none of the root
choices needs to be remembered to identify the set of possible roots
once S is known.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open StateMaximum
variable {n h k : ℕ} (I : Market n) {H A S W : Finset (Agent n)}
  {T : StateMaximum.Trace (Agent n)}

def levels (h j : ℕ) : Level (Agent n) where
  target := I.target (h-j)
  rank := I.priority (h-j)
  inj := I.priority_inj

variable {I}

theorem Initial.level_targets (hw : I.Initial W) (i : ℕ) (hi : i < W.card)
    (p : Agent n) : (I.levels W.card (i+1)).target p ∈ W := by
  have hn : W.card ≤ n := by simpa using card_le_univ W
  change I.target _ p ∈ W
  apply (hw.position (e := (p,I.target (W.card-(i+1)) p))).mp
  rw [I.target_position _ (by omega)]
  omega

variable (I)

theorem force_aux (hh : h ≤ n) (hk : k ≤ h)
    (ht : T ∈ Trace.paths (I.levels h) H A k)
    (hs : H ∪ Trace.top T ⊆ S)
    (hu : Trace.top T ⊆ I.frontier (h-k) S) :
    A ⊆ S ∩ I.frontier h S := by
  induction k generalizing T with
  | zero =>
    obtain ⟨_,rfl⟩ := (Trace.mem_zero _ _ _).mp ht
    exact subset_inter (subset_union_right.trans hs) hu
  | succ k ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (Trace.mem_step _ _ _).mp ht
    have hb : B ⊆ S := subset_union_right.trans hs
    have hx : B ⊆ S ∩ I.frontier (h-(k+1)) S := subset_inter hb hu
    apply ih (by omega) hv ((union_subset_union (Subset.refl H) he.sub).trans hs)
    intro p hp
    obtain ⟨q,hq,ht',hr⟩ := he.beats _ hp
    have ha := I.frontier_advance (r := h-(k+1)) (by omega) (hx (he.sub hp)) (hx hq)
      ht'.symm hr
    rw [show h-(k+1)+1 = h-k by omega] at ha
    exact (mem_inter.mp ha).2

theorem force_roots (hh : h ≤ n) (hk : k ≤ h)
    (ht : T ∈ Trace.paths (I.levels h) H A k)
    (hu : Trace.top T ⊆ I.frontier (h-k) H \ H) :
    A ⊆ (H ∪ Trace.top T) ∩ I.frontier h (H ∪ Trace.top T) :=
  I.force_aux hh hk ht Subset.rfl (hu.trans
    (sdiff_subset.trans (I.frontier_mono _ subset_union_left)))

end StableMatching.Market
