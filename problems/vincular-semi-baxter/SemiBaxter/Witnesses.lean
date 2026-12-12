import SemiBaxter.Patterns

/-!
Insert an extremum z. Old adjacent pairs on either side see exactly
the old witnesses. At the two new adjacencies, at most one can violate
avoidance. If neither does, the old boundary pair was safe as well.
-/

namespace SemiBaxter
open Family Side

variable {f : Family} {s : Side} {p q l r : Word} {u v z : ℕ}

theorem Witness.mono (h : Witness f l u v r) (hl : l ⊆ p) (hr : r.Sublist q) :
    Witness f p u v q := by
  cases f with
  | A =>
    obtain ⟨a,ha,b,hb,h'⟩ := h
    exact ⟨a,hl ha,b,hr.subset hb,h'⟩
  | B =>
    obtain ⟨a,b,hab,h'⟩ := h
    exact ⟨a,b,hab.trans hr,h'⟩

theorem Witness.inactive (h : Witness f l u v r) : ¬ active f l u r := by
  intro act
  cases f with
  | A =>
    obtain ⟨a,ha,b,hb,hua,hab,_⟩ := h
    exact act ⟨a,ha,b,hb,hua,hab⟩
  | B =>
    obtain ⟨a,b,hab,_,h1,h2⟩ := h
    exact act ⟨a,b,hab,h1,h2⟩

theorem extreme_witness (h : Extreme f z (l ++ r)) :
    ¬ Witness f l u z r ↔ active f l u r := by
  refine ⟨?_, fun act hw => hw.inactive act⟩
  intro hn
  cases f with
  | A =>
    rintro ⟨a,ha,b,hb,hua,hab⟩
    exact hn ⟨a,ha,b,hb,hua,hab,h b (List.mem_append_right _ hb)⟩
  | B =>
    rintro ⟨a,b,hab,h1,h2⟩
    exact hn ⟨a,b,hab,h a (List.mem_append_right _ (hab.subset (by simp))),h1,h2⟩

theorem extreme_safe (h : Extreme f z (l ++ r)) : ¬ Witness f l z v r :=
  fun hw => hw.inactive (marked_active (extreme_marked h))

theorem witness_right (h : high f z v) :
    Witness f l u v (p ++ z :: q) ↔ Witness f l u v (p ++ q) := by
  refine ⟨?_, fun hw => hw.mono (fun _ hx => hx)
    ((List.Sublist.cons z (List.Sublist.refl q)).append_left p)⟩
  intro hw
  cases f with
  | A =>
    obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := hw
    refine ⟨a,ha,b,?_,h1,h2,h3⟩
    rw [List.mem_append, List.mem_cons] at hb
    rcases hb with hh | rfl | hh
    · exact List.mem_append_left _ hh
    · exact False.elim (Nat.lt_asymm h3 h)
    · exact List.mem_append_right _ hh
  | B =>
    obtain ⟨a,b,hab,h1,h2,h3⟩ := hw
    refine ⟨a,b,?_,h1,h2,h3⟩
    rw [subpair_insert] at hab
    rcases hab with hh | ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact hh
    · exact False.elim (Nat.lt_asymm (Nat.lt_trans h1 h2) h)
    · exact False.elim (Nat.lt_asymm h1 h)

theorem witness_left (h : high f z v) :
    Witness f (p ++ z :: q) u v r ↔ Witness f (p ++ q) u v r := by
  refine ⟨?_, fun hw => hw.mono
    ((List.Sublist.cons z (List.Sublist.refl q)).append_left p).subset (.refl _)⟩
  intro hw
  cases f with
  | A =>
    obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := hw
    refine ⟨a,?_,b,hb,h1,h2,h3⟩
    rw [List.mem_append, List.mem_cons] at ha
    rcases ha with hh | rfl | hh
    · exact List.mem_append_left _ hh
    · exact False.elim (Nat.lt_asymm (Nat.lt_trans h2 h3) h)
    · exact List.mem_append_right _ hh
  | B => exact hw

theorem violation_right (hu : high f z u) (hv : high f z v) :
    violation f s l u v (p ++ z :: q) ↔ violation f s l u v (p ++ q) := by
  cases s with
  | after => exact witness_right hv
  | before => exact witness_right hu

theorem violation_left (hu : high f z u) (hv : high f z v) :
    violation f s (p ++ z :: q) u v r ↔ violation f s (p ++ q) u v r := by
  cases s with
  | after => exact witness_left hv
  | before => exact witness_left hu

end SemiBaxter
