import MaximizerStructure.Move

/-!
The shadow map replaces the old final offer f by g. The lift keeps f
as well precisely when it occurred and g's receiver was occupied.
The original history can be read back from either representation.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

def both (f g : Event n) (X : History n) : Prop :=
  f ∈ X ∧ g.2 ∈ X.image Prod.snd

def lower (f g : Event n) (X : History n) : History n := X.image (shadow f g)

def lift (f g : Event n) (X : History n) : History n :=
  if both f g X then insert f (lower f g X) else lower f g X

theorem lower_lift (f g : Event n) (X : History n) : lower f g X ⊆ lift f g X := by
  unfold lift
  split
  · exact subset_insert _ _
  · exact Subset.rfl

theorem mem_lower (g : Event n) (ha : a ∈ X) (hn : a ≠ f) : a ∈ lower f g X :=
  mem_image.mpr ⟨a,ha,by simp [shadow,hn]⟩

theorem mem_lift (g : Event n) (ha : a ∈ X) (hn : a ≠ f) : a ∈ lift f g X :=
  lower_lift _ _ _ (mem_lower g ha hn)

theorem erased (f g : Event n) (X : History n) : X.erase f ⊆ lower f g X := by
  intro a ha
  exact mem_lower g (mem_erase.mp ha).2 (mem_erase.mp ha).1

theorem full_lift (f : Event n) (ht : g.2 ∈ X.image Prod.snd) : X ⊆ lift f g X := by
  intro a ha
  by_cases hn : a = f
  · subst a
    rw [lift,if_pos (show both _ _ _ from ⟨ha,ht⟩)]
    exact mem_insert_self _ _
  · exact mem_lift g ha hn

theorem resolve_lift (f g : Event n) (he : f ∈ X)
    (ht : g.2 ∈ X.image Prod.snd) : lift f g X = insert g X := by
  rw [lift,if_pos (show both _ _ _ from ⟨he,ht⟩)]
  ext a
  by_cases ha : a = f
  · subst a
    simp [he]
  by_cases hb : a = g
  · subst a
    exact iff_of_true (mem_insert_of_mem (mem_image.mpr ⟨f,he,by simp [shadow]⟩))
      (mem_insert_self _ _)
  rw [mem_insert,mem_insert,or_iff_right ha,or_iff_right hb]
  constructor
  · intro hm
    obtain ⟨b,hb',heq⟩ := mem_image.mp hm
    unfold shadow at heq
    split at heq
    · exact False.elim (hb heq.symm)
    · exact heq ▸ hb'
  · exact fun h => mem_lower _ h ha

theorem lift_insert (f g e : Event n) (X : History n) :
    lift f g (insert e X) = if both f g (insert e X)
      then insert f (insert (shadow f g e) (lift f g X))
      else insert (shadow f g e) (lift f g X) := by
  have hm : both f g X → both f g (insert e X) := by
    intro h
    exact ⟨mem_insert_of_mem h.1,image_subset_image (subset_insert _ _) h.2⟩
  simp only [lift,lower,image_insert]
  split_ifs with h h' h''
  · ext a
    simp only [mem_insert]
    tauto
  · rfl
  · exact False.elim (h (hm h''))
  · rfl

theorem decode_lower (f : Event n) (hn : g ∉ X) :
    (lower f g X).image (shadow g f) = X := by
  rw [lower,image_image]
  refine Eq.trans (image_congr (g := id) ?_) image_id
  intro x hx
  have h : x ≠ g := fun eq => hn (eq ▸ hx)
  by_cases he : x = f
  · simp [he,shadow]
  · simp [he,h,shadow]

theorem decode_lift (f : Event n) (hn : g ∉ X) :
    (lift f g X).image (shadow g f) = X := by
  rw [lift]
  split
  · rename_i h
    have hfg : f ≠ g := fun eq => hn (eq ▸ h.1)
    rw [image_insert,decode_lower f hn]
    simp [shadow,hfg,h.1]
  · exact decode_lower _ hn

theorem not_lower (X : History n) (hne : f ≠ g) : f ∉ lower f g X := by
  intro h
  obtain ⟨a,_,he⟩ := mem_image.mp h
  unfold shadow at he
  split at he
  · exact hne he.symm
  · contradiction

end StableMatching.Market.Move
