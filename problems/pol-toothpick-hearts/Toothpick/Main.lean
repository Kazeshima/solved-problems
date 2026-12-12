import Toothpick.Faces
import Toothpick.StenCount
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finite.Prod

/-! Finiteness, direct inverses between geometric shapes and the count theorem. -/

namespace Toothpick

theorem frame_occupied {n : ℕ} {x y : ℤ} {d : Dir} (h : Frame n x y d) : T n x y := by
  cases d <;> exact h.2.2.1

theorem rectangles_finite (n : ℕ) : (rectangles n).Finite := by
  have hb := Set.finite_Icc (-(n : ℤ)-1) (n : ℤ)
  refine (hb.prod (hb.prod (Set.finite_univ (α := Bool)))).subset ?_
  rintro ⟨u,v,b⟩ h
  have hc := (rectangle_iff n _).mp h
  change Frame n _ _ _ at hc
  have ht := speed (frame_occupied hc)
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  cases b <;> rw [center] at ht <;> split at ht <;> simp only [Within] at ht <;>
    split at ht <;> omega

theorem frames_finite (n : ℕ) : (frames n).Finite := by
  refine ((rectangles_finite n).image center).subset ?_
  intro p h
  refine ⟨corner p, (rectangle_iff n _).mpr ?_, center_corner h⟩
  rwa [center_corner h]

theorem hearts_finite (s : Bool) (n : ℕ) : (hearts (Q s (n+2))).Finite := by
  refine ((frames_finite n).image toHeart).subset ?_
  intro p h
  exact ⟨toFrame p, toFrame_spec s n h⟩

def toRoom (p : Site) : Room := corner (toFrame p)
def fromRoom (p : Room) : Site := toHeart (center p)

theorem toRoom_spec (s : Bool) (n : ℕ) {p : Site} (h : p ∈ hearts (Q s (n+2))) :
    toRoom p ∈ rectangles n ∧ fromRoom (toRoom p) = p := by
  obtain ⟨hf, hi⟩ := toFrame_spec s n h
  rw [rectangle_iff, fromRoom, toRoom, center_corner hf]
  exact ⟨hf, hi⟩

theorem fromRoom_spec (s : Bool) (n : ℕ) {p : Room} (h : p ∈ rectangles n) :
    fromRoom p ∈ hearts (Q s (n+2)) ∧ toRoom (fromRoom p) = p := by
  obtain ⟨hh, hi⟩ := toHeart_spec s n ((rectangle_iff n p).mp h)
  rw [toRoom, fromRoom, hi, corner_center]
  exact ⟨hh, rfl⟩

theorem cells_finite (s : Bool) (n : ℕ) : (cellHearts (Q s (n+2))).Finite := by
  refine ((hearts_finite s n).image anchor).subset ?_
  intro p h
  exact ⟨site p, (site_iff _ _).mpr h, anchor_site p⟩

theorem faces_finite (n : ℕ) : (faces (ordinary n)).Finite := by
  rw [faces_eq]
  exact rectangles_finite n

def forward (p : Cell) : Room := toRoom (site p)
def backward (p : Room) : Cell := anchor (fromRoom p)

theorem forward_spec (s : Bool) (n : ℕ) {p : Cell} (h : p ∈ cellHearts (Q s (n+2))) :
    forward p ∈ faces (ordinary n) ∧ backward (forward p) = p := by
  obtain ⟨hm, hi⟩ := toRoom_spec s n ((site_iff _ p).mpr h)
  rw [faces_eq, backward, forward, hi, anchor_site]
  exact ⟨hm, rfl⟩

theorem backward_spec (s : Bool) (n : ℕ) {p : Room} (h : p ∈ faces (ordinary n)) :
    backward p ∈ cellHearts (Q s (n+2)) ∧ forward (backward p) = p := by
  rw [faces_eq] at h
  obtain ⟨hm, hi⟩ := fromRoom_spec s n h
  rw [forward, backward, anchor_iff, site_anchor]
  exact ⟨hm, hi⟩

/-- Count of hearts in generation m of the geometric Q-toothpick process. -/
noncomputable def A188346 (m : ℕ) := (cellHearts (Q true m)).ncard

/-- Column two of A211008, with ordinary toothpicks of length two. -/
noncomputable def A211008_two (n : ℕ) := (faces (ordinary n)).ncard

theorem pol_shift (n : ℕ) : A188346 (n+2) = A211008_two n := by
  rw [A211008_two, faces_eq, A188346, cell_count]
  exact (heart_frame_count true n).trans (frame_rectangle_count n)

/-- Pol's 2012 conjecture in its stated range. -/
theorem pol {m : ℕ} (hm : 3 ≤ m) : A188346 m = A211008_two (m-2) := by
  have h := pol_shift (m-2)
  rwa [show m-2+2 = m by omega] at h

theorem pol_johnston (n : ℕ) : (cellHearts (Q false (n+2))).ncard = A211008_two n := by
  rw [johnston_eq]
  exact pol_shift n

end Toothpick
