import MaximizerStructure.SoleMove

/-!
Project every new history by coalescing g with f. The insertion gives
an exact difference of counts. In the general safe case an extra
state occurs precisely when f can be deleted from the old history
while the old f and another bidder at g's receiver were present.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y : History n}

variable (m : I.Move T f g)
include m

theorem reverse_event (he : e ∈ insert g T) : shadow g f e ∈ T := by
  by_cases hn : e = g
  · simpa [shadow,hn] using held_subset m.win
  · simpa [shadow,hn] using (mem_insert.mp he).resolve_left hn

theorem reverse_beats (ha : a ∈ T) (hb : e ∈ insert g T)
    (h : (I.insertOffer f g).Beats e a) : e ∈ T ∧ I.Beats e a := by
  have hn : e ≠ g := by
    intro he
    have := h.2
    subst e
    simp [insertOffer] at this
  have hm : a ≠ g := fun eq => m.absent (eq ▸ ha)
  exact ⟨(mem_insert.mp hb).resolve_left hn,h.1,by simpa [insertOffer,hn,hm] using h.2⟩

theorem reverse_ready (hs : X ⊆ insert g T) (he : e ∈ insert g T) (hne : e ≠ f)
    (hr : (I.insertOffer f g).Ready X e) :
    I.Ready (X.erase g) (shadow g f e) := by
  have he' := m.reverse_event he
  intro a ha
  have hac := (m.earlier_shadow he').mpr ha
  have eq : shadow f g (shadow g f e) = e := by
    by_cases h : e = g
    · simp [shadow,h]
    · simp [shadow,h,hne]
  rw [eq] at hac
  obtain ⟨ha',b,hb,hba⟩ := hr a hac
  have ham := (m.stop.reach.previous he' a ha).1
  obtain ⟨hb',hb''⟩ := m.reverse_beats ham (hs hb) hba
  exact ⟨mem_erase.mpr ⟨fun h => m.absent (h ▸ ham),ha'⟩,b,
    mem_erase.mpr ⟨fun h => m.absent (h ▸ hb'),hb⟩,hb''⟩

omit m in
theorem reverse_sub (f g : Event n) (X : History n) : X.erase g ⊆ X.image (shadow g f) := by
  intro a ha
  exact mem_image.mpr ⟨a,(mem_erase.mp ha).2,by simp [shadow,(mem_erase.mp ha).1]⟩

theorem reverse (hx : (I.insertOffer f g).Reach X) (hs : X ⊆ insert g T) :
    I.Reach (X.image (shadow g f)) := by
  induction hx with
  | start => rw [image_empty]; exact .start
  | @step Y e hy hn hr ih =>
    rw [image_insert]
    have hsub := (subset_insert e Y).trans hs
    by_cases hne : e = f
    · subst e
      have hg := (hr g (m.earlier_win.mpr (.inl rfl))).1
      have hm : shadow g f f ∈ Y.image (shadow g f) :=
        mem_image.mpr ⟨g,hg,by simp [shadow,m.ne]⟩
      rw [insert_eq_of_mem hm]
      exact ih hsub
    · exact append_ready (ih hsub)
        ((m.reverse_ready hsub (hs (mem_insert_self _ _)) hne hr).mono (reverse_sub _ _ Y))

theorem reverse_both (hx : (I.insertOffer f g).Reach X) (h : f ∈ X) :
    both f g (X.image (shadow g f)) := by
  obtain ⟨hg,b,hb,hbg⟩ := hx.previous h g (m.earlier_win.mpr (.inl rfl))
  have hne : b ≠ g := fun he => hbg.2.ne (congrArg (I.insertOffer f g).keep he.symm)
  exact ⟨mem_image.mpr ⟨g,hg,by simp [shadow]⟩,
    mem_image.mpr ⟨b,mem_image.mpr ⟨b,hb,by simp [shadow,hne]⟩,hbg.1⟩⟩

theorem reverse_lower (hx : (I.insertOffer f g).Reach X) :
    lower f g (X.image (shadow g f)) = X.erase f := by
  have hg : f ∈ X → g ∈ X := fun h =>
    (hx.previous h g (m.earlier_win.mpr (.inl rfl))).1
  rw [lower,image_image]
  ext a
  constructor
  · intro hm
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
    by_cases hxf : x = f
    · subst x
      simp [shadow,m.ne,m.ne.symm,hg hx']
    by_cases hxg : x = g
    · subst x
      simp [shadow,m.ne,m.ne.symm,hx']
    · simp [shadow,hxg,hxf,hx']
  · intro ha
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    refine mem_image.mpr ⟨a,ha',?_⟩
    by_cases hag : a = g
    · simp [shadow,hag]
    · simp [shadow,hag,hne]

end StableMatching.Market.Move
