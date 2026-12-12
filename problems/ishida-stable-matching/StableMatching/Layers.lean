import StableMatching.Requirements

/-!
For a history with k later offers, the number of histories with k+1
later offers is 2^(n−1−c). Here c counts the occupied destinations of
those k later offers together with the initial collision destination.
This gives a direct formula even when the profile is not extremal.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (k : ℕ)

def level : Finset (History n) := I.states.filter (fun Y => (Y \ I.first).card = k)

variable {I k} {f : Event n} {T X Y B : History n}

theorem mem_level :
    Y ∈ I.level k ↔ I.Reach Y ∧ (Y \ I.first).card = k := by
  simp [level, states]

namespace Collision
variable (hc : I.Collision f)
include hc

theorem cover (ht : I.Terminal T) (hx : I.Reach X)
    (hl : (X \ I.first).card < (T \ I.first).card) :
    I.seen f X ⊆ I.first.image Prod.snd := by
  obtain ⟨Z,e,hz,_,hc',fresh,can,he⟩ := ht.reach.before_later hl
  have hh := (hc.mandatory (hz.free_of_later fresh can he)).1
  unfold seen at hh ⊢
  rwa [same_late hc.distinct hz hx hc'] at hh

theorem choices (ht : I.Terminal T) (hx : I.Reach X)
    (hl : (X \ I.first).card < (T \ I.first).card) (hb : B ⊆ I.first) :
    I.required f X ⊆ B ↔
      ∃ Y ∈ I.level ((X \ I.first).card+1), Y ∩ I.first = B := by
  constructor
  · intro hm
    have aux : ∀ j ≤ (X \ I.first).card+1,
        ∃ Y ∈ I.level j, Y ∩ I.first = B := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨B,mem_level.mpr ⟨first_reach hb,?_⟩,inter_eq_left.mpr hb⟩
        rw [sdiff_eq_empty_iff_subset.mpr hb,card_empty]
      | succ j ih =>
        intro hj
        obtain ⟨Y,hy,hyb⟩ := ih (by omega)
        obtain ⟨hyr,hyc⟩ := mem_level.mp hy
        have hsub : I.required f X ⊆ Y := hm.trans (by rw [←hyb]; exact inter_subset_left)
        have hle := hc.late_le hx hyr (by omega)
        have hfree := hc.sufficient (hc.cover ht hx hl) hsub hle
        obtain ⟨a,hn,can,ha⟩ := hyr.free_extend hfree
        refine ⟨insert a Y,mem_level.mpr ⟨hyr.step hn can,by rw [later_step hn ha,hyc]⟩,?_⟩
        rw [←hyb]
        ext b
        by_cases h : b = a
        · simp [h,ha]
        · simp [h]
    exact aux _ (le_refl _)
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨hyr,hyc⟩ := mem_level.mp hy
    obtain ⟨Z,e,hz,sub,hc',fresh,can,he⟩ := hyr.before_later
      (show (X \ I.first).card < (Y \ I.first).card by omega)
    have hh := (hc.mandatory (hz.free_of_later fresh can he)).2
    unfold required seen at hh
    rw [same_late hc.distinct hz hx hc'] at hh
    exact subset_inter (hh.trans sub) hc.required_sub

theorem layer_formula (ht : I.Terminal T) (hx : I.Reach X)
    (hl : (X \ I.first).card < (T \ I.first).card) :
    (I.level ((X \ I.first).card+1)).card = 2^(n-((I.seen f X).card+1)) := by
  let R := I.required f X
  have hr : R ⊆ I.first := hc.required_sub
  have contains : ∀ Y ∈ I.level ((X \ I.first).card+1), R ⊆ Y ∩ I.first :=
    fun Y hy => (hc.choices ht hx hl inter_subset_right).mpr ⟨Y,hy,rfl⟩
  have hcard : (I.first \ R).powerset.card = 2^(n-((I.seen f X).card+1)) := by
    rw [card_powerset,card_sdiff hr,first_card,hc.required_card (hc.cover ht hx hl)]
  rw [←hcard]
  apply card_bij (fun Y _ => (Y ∩ I.first) \ R)
  · intro Y _
    exact mem_powerset.mpr (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
  · intro Y hy Z hz heq
    have hy' := contains Y hy
    have hz' := contains Z hz
    obtain ⟨hyr,hyc⟩ := mem_level.mp hy
    obtain ⟨hzr,hzc⟩ := mem_level.mp hz
    have same := same_late hc.distinct hyr hzr (hyc.trans hzc.symm)
    ext a
    have hx' : a ∈ (Y ∩ I.first) \ R ↔ a ∈ (Z ∩ I.first) \ R := by rw [heq]
    have hl' : a ∈ Y \ I.first ↔ a ∈ Z \ I.first := by rw [same]
    by_cases h : a ∈ R
    · exact iff_of_true (mem_inter.mp (hy' h)).1 (mem_inter.mp (hz' h)).1
    by_cases ha : a ∈ I.first
    · simpa only [mem_sdiff,mem_inter,ha,h,not_false_eq_true,and_true] using hx'
    · simpa only [mem_sdiff,ha,not_false_eq_true,and_true] using hl'
  · intro C hC
    have hsub := mem_powerset.mp hC
    have hs : C ∪ R ⊆ I.first := union_subset (hsub.trans sdiff_subset) hr
    obtain ⟨Y,hy,hy'⟩ := (hc.choices ht hx hl hs).mp subset_union_right
    refine ⟨Y,hy,?_⟩
    rw [hy']
    ext a
    have hn : a ∈ C → a ∉ R := fun h => (mem_sdiff.mp (hsub h)).2
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h,hn h⟩⟩

end Collision
end StableMatching.Market
