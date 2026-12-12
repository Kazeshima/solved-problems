import SemiBaxter.Future

/-!
Insert letters from right to left in the sorted supply. A new extremum is
a record in precisely the distinguished child. Inserting that extremum
cannot change the record status of any older letter.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Side

def record (f : Family) (x : ℕ) (w : Word) : Prop :=
  match f with
  | A => ¬ ∃ y, y < x ∧ [y,x].Sublist w
  | B => ¬ ∃ y, x < y ∧ [x,y].Sublist w

def stamp (f : Family) (a w : Word) : Bits :=
  a.map (fun x => decide (record f x w))

variable {f : Family} {z x : ℕ} {a l r v w : Word} {s : Side}

theorem old_record (h : high f z x) :
    record f x (l ++ z :: r) ↔ record f x (l ++ r) := by
  cases f with
  | A =>
    change x < z at h
    constructor
    · rintro hn ⟨y,hy,hs⟩
      exact hn ⟨y,hy,subpair_insert.mpr (.inl hs)⟩
    · rintro hn ⟨y,hy,hs⟩
      rcases subpair_insert.mp hs with hh | hh | hh
      · exact hn ⟨y,hy,hh⟩
      · omega
      · omega
  | B =>
    change z < x at h
    constructor
    · rintro hn ⟨y,hy,hs⟩
      exact hn ⟨y,hy,subpair_insert.mpr (.inl hs)⟩
    · rintro hn ⟨y,hy,hs⟩
      rcases subpair_insert.mp hs with hh | hh | hh
      · exact hn ⟨y,hy,hh⟩
      · omega
      · omega

theorem boundary_record (h : Extreme f z w) :
    record f z (boundary f z w) := by
  cases f with
  | A =>
    rintro ⟨y,hy,hh⟩
    change [y,z].Sublist (z :: w) at hh
    rcases List.sublist_cons_iff.mp hh with hw | ⟨m,he,_⟩
    · exact h.fresh (hw.subset (by simp))
    · exact hy.ne (List.cons.inj he).1
  | B =>
    rintro ⟨y,hy,hh⟩
    change [z,y].Sublist (w ++ z :: []) at hh
    rcases subpair_insert.mp hh with hw | h1 | h2
    · rw [List.append_nil] at hw
      exact h.fresh (hw.subset (by simp))
    · exact h.fresh h1.1
    · exact List.not_mem_nil h2.2

theorem new_record (hz : Extreme f z w) (hv : v ∈ children f s z w) :
    record f z v ↔ v = boundary f z w := by
  refine ⟨?_,fun he => he.symm ▸ boundary_record hz⟩
  intro hr
  obtain ⟨l,r,rfl,_,rfl⟩ := child_mem.mp hv
  cases f with
  | A =>
    cases l with
    | nil => rfl
    | cons y l =>
      exact False.elim (hr ⟨y,hz y (by simp),subpair_insert.mpr (.inr (.inl ⟨by simp,rfl⟩))⟩)
  | B =>
    cases r with
    | nil => simp [boundary]
    | cons y r =>
      exact False.elim (hr ⟨y,hz y (by simp),subpair_insert.mpr (.inr (.inr ⟨rfl,by simp⟩))⟩)

theorem stamp_child (ha : Extreme f z a) (hw : w.Perm a)
    (hv : v ∈ children f s z w) :
    stamp f (z :: a) v = decide (v = boundary f z w) :: stamp f a w := by
  rw [stamp, List.map_cons, stamp, new_record (ha.perm hw) hv]
  obtain ⟨l,r,rfl,_,rfl⟩ := child_mem.mp hv
  rw [List.cons.injEq]
  constructor
  · by_cases he : l ++ z :: r = boundary f z (l ++ r) <;> simp [he]
  apply List.map_congr_left
  intro i hi
  simp only [old_record (ha i hi)]

end SemiBaxter
