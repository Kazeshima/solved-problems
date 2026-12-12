import SemiBaxter.Gaps

/-! The generating tree as an ordinary list with one node per permutation. -/

noncomputable section
namespace SemiBaxter
open Classical Family Side

def give (f : Family) (s : Side) (z : ℕ) (l r : Word) : List Word :=
  if Legal f s l r then [l ++ z :: r] else []

def children (f : Family) (s : Side) (z : ℕ) (w : Word) : List Word :=
  gaps (give f s z) [] w

def nextBits (f : Family) (w : Bits) : List Bits :=
  gaps (fun a b => [update f a b]) [] w

variable {f : Family} {s : Side} {p w v : Word} {z : ℕ}

theorem children_track (s : Side) (hd : w.Nodup) (h : Extreme f z w) :
    (children f s z w).map (tape f) = nextBits f (tape f w) := by
  rw [children, gaps_map, nextBits]
  apply Tracks.all (s := s)
  rintro a b rfl
  simp only [List.nil_append, give]
  by_cases ha : Legal f s a b
  · rw [if_pos ha, if_pos ha, List.map_singleton, update_correct hd h]
  · rw [if_neg ha, if_neg ha, List.map_nil]

theorem gaps_mem {α β : Type} {F : List α → List α → List β} {p w : List α} {x : β} :
    x ∈ gaps F p w ↔ ∃ a b, w = a ++ b ∧ x ∈ F (p ++ a) b := by
  induction w generalizing p with
  | nil => simp [gaps]
  | cons y w ih =>
    rw [gaps, List.mem_append, ih]
    constructor
    · rintro (hx | ⟨a,b,rfl,hx⟩)
      · exact ⟨[],_,rfl,by simpa using hx⟩
      · exact ⟨y :: a,b,rfl,by simpa using hx⟩
    · rintro ⟨a,b,he,hx⟩
      cases a with
      | nil =>
        simp only [List.nil_append] at he
        subst b
        exact .inl (by simpa using hx)
      | cons j a =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact .inr ⟨a,b,rfl,by simpa using hx⟩

@[simp] theorem give_mem {l r : Word} :
    v ∈ give f s z l r ↔ Legal f s l r ∧ v = l ++ z :: r := by
  by_cases h : Legal f s l r <;> simp [give,h]

theorem child_mem :
    v ∈ children f s z w ↔ ∃ l r, w = l ++ r ∧ Legal f s l r ∧ v = l ++ z :: r := by
  simp only [children, gaps_mem, give_mem, List.nil_append]

theorem erase_child (h : v ∈ children f s z w) (hz : z ∉ w) : v.erase z = w := by
  obtain ⟨l,r,rfl,_,rfl⟩ := child_mem.mp h
  rw [List.erase_append_right _ (fun h => hz (List.mem_append_left _ h)), List.erase_cons_head]

theorem give_nodup (f : Family) (s : Side) (z : ℕ) (p w : Word) : (give f s z p w).Nodup := by
  unfold give
  split <;> simp

theorem gaps_nodup (p w : Word) (hz : z ∉ w) : (gaps (give f s z) p w).Nodup := by
  induction w generalizing p with
  | nil => exact give_nodup _ _ _ _ _
  | cons x w ih =>
    have hne : z ≠ x := fun he => hz (by simp [he])
    rw [gaps, List.nodup_append]
    refine ⟨give_nodup _ _ _ _ _, ih _ (fun hh => hz (.tail _ hh)), ?_⟩
    intro v hv hg
    obtain ⟨_,rfl⟩ := give_mem.mp hv
    obtain ⟨a,b,_,he⟩ := gaps_mem.mp hg
    have hh := (give_mem.mp he).2
    rw [List.append_assoc, List.append_assoc, List.singleton_append] at hh
    exact hne (List.cons.inj (List.append_cancel_left hh)).1

theorem children_nodup (h : Extreme f z w) (s : Side) : (children f s z w).Nodup :=
  gaps_nodup _ _ h.fresh

end SemiBaxter
