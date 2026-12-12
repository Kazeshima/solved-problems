import Dyadic.Charts

/-! Disjointness and containment of the eight zones at each node. -/

namespace Sieve

variable {c : Bool} {k p x y : ℤ} {d e : Dir}

theorem strip_fits (c : Bool) (d : Dir) (hk : 2 ≤ k) :
    (strip c k d).Fits (region c k) := by
  cases c <;> cases d <;> simp [strip, Box.Fits, region, whole, quarter] <;> omega

theorem child_fits (c : Bool) (d : Dir) (hk : 2 ≤ k) :
    (child c k d).Fits (region c k) := by
  cases c <;> cases d <;>
    simp [Box.Fits, region, whole, child, chart, quarter, Box.mirrorX,
      Box.mirrorY, Box.move, Box.turn] <;> omega

theorem part_fits (c : Bool) (d : Dir) (hp : 0 < p) (hpk : 2*p ≤ k) :
    (part c k d p).Fits (strip c k d) := by
  cases c <;> cases d <;>
    simp [Box.Fits, strip, part, east, north, westArm, southArm,
      Box.mirrorX, Box.mirrorY, Box.move] <;> omega

theorem strip_distance (h : (strip c k d).Has x y) :
    1 ≤ distance c k d x y ∧ distance c k d x y < k := by
  cases c <;> cases d <;> simp only [Box.Has, strip, distance] at * <;> omega

theorem part_has (h : (strip c k d).Has x y) (p : ℤ) :
    (part c k d p).Has x y ↔ p ≤ distance c k d x y ∧ distance c k d x y < 2*p := by
  cases c <;> cases d <;>
    simp only [Box.Has, strip, distance, part, east, north, westArm, southArm,
      Box.mirrorX, Box.mirrorY, Box.move] at * <;> omega

theorem strips_disjoint (h : (strip c k d).Has x y) (g : (strip c k e).Has x y) :
    d = e := by
  cases c <;> cases d <;> cases e <;> first | rfl |
    (simp only [Box.Has, strip] at h g; omega)

theorem children_disjoint (h : (child c k d).Has x y) (g : (child c k e).Has x y) :
    d = e := by
  cases c <;> cases d <;> cases e <;> first | rfl |
    (simp only [Box.Has, child, chart, quarter, Box.mirrorX, Box.mirrorY, Box.move, Box.turn] at h g
     omega)

theorem mixed_disjoint (h : (strip c k d).Has x y) (g : (child c k e).Has x y) :
    False := by
  cases c <;> cases d <;> cases e <;>
    simp only [Box.Has, strip, child, chart, quarter, Box.mirrorX, Box.mirrorY,
      Box.move, Box.turn] at h g <;> omega

end Sieve
