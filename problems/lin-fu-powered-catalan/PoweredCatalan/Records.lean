import PoweredCatalan.Ascents

/-! The right-to-left maximum values, including the ones hidden
by the right factor after gluing. -/

namespace PoweredCatalan
open Finset

def records : Word → Finset ℕ
  | [] => ∅
  | u::s => if ∀ y ∈ s, y < u then insert u (records s) else records s

def rmax (a : Word) := (records a).card

variable {u v j k M x : ℕ} {a s l r : Word}

theorem mem_records (h : u ∈ records s) : u ∈ s := by
  induction s with
  | nil => simp [records] at h
  | cons y s ih =>
    rw [records] at h
    split at h
    · rcases mem_insert.mp h with rfl|e
      · exact .head _
      · exact .tail _ (ih e)
    · exact .tail _ (ih h)

namespace Separate

theorem rec_split (h : Separate x M l r) :
    records (l ++ x::r) = (records l).filter (high r < ·) ∪ records (x::r) := by
  induction l with
  | nil => simp [records]
  | cons u l ih =>
    have hu := (h.left u (.head _)).1
    have hh := ih h.tail
    have he : (∀ y ∈ l ++ x::r, y < u) ↔ (∀ y ∈ l, y < u) ∧ high r < u := by
      rw [high_test (lt_trans h.mid.1 hu)]
      constructor
      · intro g
        exact ⟨fun i hi => g i (List.mem_append_left _ hi),
          fun i hi => g i (List.mem_append_right _ (.tail _ hi))⟩
      · rintro ⟨f,g⟩ i hi
        rcases List.mem_append.mp hi with hi|hi
        · exact f i hi
        · rcases List.mem_cons.mp hi with rfl|e
          · exact hu
          · exact g i e
    rw [List.cons_append,records,hh]
    simp only [he]
    conv_rhs => rw [records]
    by_cases hn : ∀ y ∈ l, y < u
    · rw [if_pos hn,filter_insert]
      by_cases hb : high r < u
      · rw [if_pos hb,if_pos ⟨hn,hb⟩,insert_union]
      · simp [hb]
    · simp [hn]

theorem drop_min (h : Separate x M l r) (hr : r ≠ []) : records (x::r) = records r := by
  have hn : ¬ ∀ y ∈ r, y < x := by
    intro g
    exact not_lt_of_ge (h.right _ (high_mem hr)).1.le (g _ (high_mem hr))
  rw [records,if_neg hn]

theorem hide (h : Separate x M l r) (hr : r ≠ []) :
    ((records l).filter (high r < ·)).card + ((records l).filter (· < high r)).card =
      rmax l := by
  rw [← card_union_of_disjoint]
  · suffices he : (records l).filter (high r < ·) ∪ (records l).filter (· < high r) =
        records l by rw [he]; rfl
    ext y
    simp only [mem_union,mem_filter]
    constructor
    · exact fun he => he.elim And.left And.left
    · intro hy
      have hn : y ≠ high r := by
        intro he
        rw [he] at hy
        exact List.disjoint_left.mp h.apart (mem_records hy) (high_mem hr)
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact .inr ⟨hy,hl⟩
      · exact .inl ⟨hy,hl⟩
  · apply disjoint_left.mpr
    intro y hy hy'
    exact not_lt_of_ge (mem_filter.mp hy).2.le (mem_filter.mp hy').2

theorem at_end (h : Separate x M l []) : records (l ++ [x]) = insert x (records l) := by
  rw [h.rec_split]
  have hp : (records l).filter (high [] < ·) = records l :=
    filter_true_of_mem fun y hy => lt_trans h.mid.1 (h.left y (mem_records hy)).1
  ext y
  simp [hp,records,or_comm]

theorem rmax_glue (h : Separate x M l r) (ht : high r < riseTop M l) :
    rmax (l ++ x::r) =
    1 + rmax l + rmax r - nonempty r -
      (((records l).filter (· < riseTop M l)).filter (· < high r)).card := by
  have hw : ((records l).filter (· < riseTop M l)).filter (· < high r) =
      (records l).filter (· < high r) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,lt_trans g.2 ht⟩,g.2⟩⟩
  rw [hw]
  by_cases hr : r = []
  · subst r
    have hn : x ∉ records l := fun g => (Nat.lt_irrefl _) (h.left _ (mem_records g)).1
    rw [rmax,h.at_end,card_insert_of_not_mem hn]
    simp [rmax,nonempty,high,records,Nat.add_comm]
  · have hh := h.hide hr
    rw [rmax,h.rec_split,h.drop_min hr,card_union_of_disjoint]
    · have he : nonempty r = 1 := if_neg hr
      unfold rmax at *
      omega
    · apply disjoint_left.mpr
      intro y hy hy'
      exact List.disjoint_left.mp h.apart (mem_records (mem_filter.mp hy).1) (mem_records hy')

theorem rec_low (h : Separate x M l r) (ht : high r < riseTop M l) :
    (records (l ++ x::r)).filter (· < riseTop M (l ++ x::r)) =
    if r = [] then insert x ((records l).filter (· < riseTop M l))
    else ((records r).filter (· < riseTop M r)).filter
      (· < min (r.headD 0) (riseTop M r)) := by
  rw [h.top ht]
  by_cases hr : r = []
  · subst r
    rw [h.at_end,if_pos rfl,if_pos rfl,filter_insert,
        if_pos (top_lower h.mid.2 (fun i hi => (h.left i hi).1))]
  · rw [if_neg hr,if_neg hr,h.rec_split,h.drop_min hr,filter_union]
    have he : r.headD 0 ≤ high r := by
      cases r with
      | nil => contradiction
      | cons u s => exact le_high (.head _)
    rw [filter_eq_empty_iff.mpr (by
      intro y hy
      have hh := (mem_filter.mp hy).2
      omega),empty_union]
    ext y
    simp only [mem_filter]
    exact ⟨fun g => ⟨⟨g.1,lt_of_lt_of_le g.2 (min_le_right _ _)⟩,g.2⟩,fun g => ⟨g.1.1,g.2⟩⟩

end Separate
end PoweredCatalan
