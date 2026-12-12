import Dyadic.Faces

/-!
Empty faces persist. At a proposed new center inside a face, the two
predecessors are either both present on the same boundary or both absent.
-/

namespace Sieve

open Toothpick

variable {n m x y : ℤ} {a : Box}

theorem V_keep (hn : n ≤ m) (h : V n x y) : V m x y := by
  unfold V at *
  split at h <;> rename_i hh
  · rw [if_pos hh]; exact persists hn h
  · rw [if_neg hh]; exact persists hn h

theorem H_keep (hn : n ≤ m) (h : H n x y) : H m x y := by
  unfold H at *
  split at h <;> rename_i hh
  · rw [if_pos hh]; exact persists hn h
  · rw [if_neg hh]; exact persists hn h

theorem Face.positive (f : Face n a) : 1 ≤ n := by
  have hp := f.proper
  unfold Box.Proper at hp
  have h := (f.v (x := a.l) (y := a.b) (by omega) (by omega) (by omega) (by omega)).mpr (.inl rfl)
  unfold V at h
  split at h <;> have := bounds h <;> omega

theorem Face.lockV (f : Face n a) (hx : a.l < x) (hxr : x < a.r) (hy : a.b ≤ y) (hyt : y ≤ a.t)
    (he : (x+y)%2 = 0) : C (n+1) x y ↔ C n x y := by
  have hn := f.positive
  have hl := f.h (x := x-1) (by omega) (by omega) hy hyt
  have hr := f.h (x := x) (by omega) hxr hy hyt
  rw [H, if_pos (by omega)] at hl
  rw [H, if_neg (by omega)] at hr
  rw [vertical (by omega) he, hl, hr, one_self]
  have hroot : x = 0 ∧ y = 0 → C n x y := by
    rintro ⟨rfl,rfl⟩
    exact (origin _).mpr hn
  tauto

theorem Face.lockH (f : Face n a) (hx : a.l ≤ x) (hxr : x ≤ a.r) (hy : a.b < y) (hyt : y < a.t)
    (ho : (x+y)%2 = 1) : C (n+1) x y ↔ C n x y := by
  have hn := f.positive
  have hd := f.v (y := y-1) hx hxr (by omega) (by omega)
  have hu := f.v (y := y) hx hxr (by omega) hyt
  rw [V, if_pos (by omega)] at hd
  rw [V, if_neg (by omega)] at hu
  rw [horizontal (by omega) ho, hd, hu, one_self, or_false]

theorem Face.next (f : Face n a) : Face (n+1) a := by
  refine ⟨f.proper, ?_, ?_⟩
  · intro x y hx hxr hy hyt
    by_cases hw : x = a.l ∨ x = a.r
    · exact iff_of_true (V_keep (by omega) ((f.v hx hxr hy hyt).mpr hw)) hw
    · refine Iff.trans ?_ (f.v hx hxr hy hyt)
      unfold V
      split <;> exact f.lockV (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro x y hx hxr hy hyt
    by_cases hw : y = a.b ∨ y = a.t
    · exact iff_of_true (H_keep (by omega) ((f.h hx hxr hy hyt).mpr hw)) hw
    · refine Iff.trans ?_ (f.h hx hxr hy hyt)
      unfold H
      split <;> exact f.lockH (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Face.persist (f : Face n a) (hm : n ≤ m) : Face m a := by
  have h : ∀ i : ℕ, Face (n+i) a := by
    intro i
    induction i with
    | zero => simpa using f
    | succ i ih =>
      rw [Int.natCast_succ, ← add_assoc]
      exact ih.next
  have ht := h (m-n).toNat
  rwa [show n+(↑(m-n).toNat:ℤ) = m by omega] at ht

end Sieve
