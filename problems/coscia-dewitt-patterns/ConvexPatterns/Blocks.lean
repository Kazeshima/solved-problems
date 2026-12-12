import ConvexPatterns.Labels
import ConvexPatterns.Arms

/-! No valley overlaps another. The valley bottoms form a prescribed
subsequence. -/
namespace ConvexPatterns
open LocalConvex List

variable {p : List ℕ} {r t u i x : ℕ}

theorem valley_labels (h : x ∈ valley r t) :
    ∃ e i, e ≤ 1 ∧ i ≤ finish r t e ∧ slot r t e i = x := by
  obtain h | h := mem_append.mp h
  · obtain ⟨i,_,hi,hx⟩ := mem_sample.mp (mem_reverse.mp h)
    exact ⟨0,i,by decide,by omega,hx⟩
  · obtain ⟨i,_,hi,hx⟩ := mem_sample.mp h
    exact ⟨1,i,by decide,by omega,hx⟩

theorem floor_mem (r t : ℕ) : floorAt r t ∈ valley r t :=
  mem_append.mpr (.inr (mem_sample.mpr ⟨0,le_rfl,by omega,slot_zero _ _ _⟩))

theorem valley_nodup (ht : t < r) : (valley r t).Nodup := by
  apply nodup_append.mpr
  refine ⟨nodup_reverse.mpr ?_,?_,?_⟩
  · exact nodup_range.map (fun _ _ h => Nat.add_left_cancel ((slot_mono ht (by decide : 0 ≤ 1)).injective h))
  · exact nodup_range.map (fun _ _ h => Nat.add_left_cancel ((slot_mono ht (le_refl 1)).injective h))
  · intro x hx hx'
    obtain ⟨i,hi,_,hi'⟩ := mem_sample.mp (mem_reverse.mp hx)
    obtain ⟨j,_,_,hj'⟩ := mem_sample.mp hx'
    have hh := slot_separate ht ht (by decide : 0 ≤ 1) (le_refl 1) (hi'.trans hj'.symm)
    omega

theorem valley_disjoint (ht : t < r) (hu : u < r) (hne : t ≠ u) :
    List.Disjoint (valley r t) (valley r u) := by
  intro x hx hx'
  obtain ⟨e,i,he,_,hi⟩ := valley_labels hx
  obtain ⟨d,j,hd,_,hj⟩ := valley_labels hx'
  exact hne (slot_separate ht hu he hd (hi.trans hj.symm)).1

theorem valleys_nodup (hp : ∀ t ∈ p, t < r) (hn : p.Nodup) :
    (p.flatMap (valley r)).Nodup := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rw [flatMap_cons]
    have ha := hp a (by simp)
    obtain ⟨hne,hn⟩ := nodup_cons.mp hn
    have ht : ∀ u ∈ t, u < r := fun u hu => hp u (by simp [hu])
    refine nodup_append.mpr ⟨valley_nodup ha, ih ht hn,?_⟩
    intro x hx hx'
    obtain ⟨u,hu,hu'⟩ := mem_flatMap.mp hx'
    exact valley_disjoint ha (ht u hu) (by rintro rfl; contradiction) hx hu'

theorem valleys_bound (hp : ∀ t ∈ p, t < r) (hx : x ∈ p.flatMap (valley r)) :
    x+16 ≤ size r ∧ x%4 ≠ 2 := by
  obtain ⟨t,ht,ht'⟩ := mem_flatMap.mp hx
  obtain ⟨e,i,he,hi,rfl⟩ := valley_labels ht'
  refine ⟨?_,slot_guard _ _ _ _ he⟩
  have hh := (slot_mono (hp t ht) he).monotone hi
  rw [end_slot (hp t ht) he] at hh
  have hu := residue_bounds (hp t ht) he
  unfold size
  omega

theorem valleys_order (p : List ℕ) (r : ℕ) :
    p.map (floorAt r) <+ p.flatMap (valley r) := by
  induction p with
  | nil => exact .slnil
  | cons a t ih =>
    exact (singleton_sublist.mpr (floor_mem r a)).append ih

end ConvexPatterns
