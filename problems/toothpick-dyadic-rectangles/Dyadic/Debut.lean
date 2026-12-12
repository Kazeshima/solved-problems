import Dyadic.Relief
import Dyadic.Rotate

namespace Sieve

/-- The box first becomes a face at stage n. -/
structure Debut (n : ℤ) (a : Box) : Prop where
  now : Face n a
  previous : ¬Face (n-1) a

variable {a b : Box} {n m k : ℤ}

theorem Debut.iff (d : Debut n a) (m : ℤ) : Face m a ↔ n ≤ m := by
  refine ⟨fun f => ?_, d.now.persist⟩
  by_contra ht
  exact d.previous (f.persist (by omega))

theorem Debut.two (d : Debut n a) : 2 ≤ n := by
  have hp := d.now.proper
  unfold Box.Proper at hp
  have hh := (d.now.h (x := a.l) (y := a.b) (by omega) (by omega)
    (by omega) (by omega)).mpr (.inl rfl)
  unfold H at hh
  split at hh <;> have := bounds hh <;> omega

theorem Debut.of_match (d : Debut n a) (g : Face m b ↔ Face n a)
    (h : Face (m-1) b ↔ Face (n-1) a) : Debut m b :=
  ⟨g.mpr d.now, fun f => d.previous (h.mp f)⟩

theorem Debut.mirrorX (d : Debut n a) : Debut n a.mirrorX :=
  ⟨d.now.mirrorX, fun f => d.previous (undo_X f)⟩

theorem Debut.mirrorY (d : Debut n a) : Debut n a.mirrorY :=
  ⟨d.now.mirrorY, fun f => d.previous (undo_Y f)⟩

theorem Debut.move (d : Debut n a) (h : Power k) (hm : n ≤ 2*k)
    (hl : -k < a.l) (hb : 0 < a.b) : Debut (2*k+n) (a.move k) := by
  have ht := d.two
  apply d.of_match
  · exact (h.base.split (by omega) (by omega)).upper_iff hl hb
  · rw [show 2*k+n-1 = 2*k+(n-1) by omega]
    exact (h.base.split (by omega) (by omega)).upper_iff hl hb

theorem Debut.turn (d : Debut n a) (h : Power k) (hm : n ≤ 2*k)
    (ha : a.Fits (quarter k)) : Debut (2*k-1+n) (a.turn k) := by
  have ht := d.two
  apply d.of_match
  · rw [show 2*k-1+n = 2*k+(n-1) by omega]
    have b := (h.base.split (j := n-1) (by omega) (by omega)).turn_iff ha
    rwa [sub_add_cancel] at b
  · rw [show 2*k-1+n-1 = 2*k+(n-2) by omega]
    have b := (h.base.split (j := n-2) (by omega) (by omega)).turn_iff ha
    rwa [show n-2+1 = n-1 by omega] at b

def waitTime (central : Bool) (k : ℤ) (d : Dir) : ℤ :=
  if central then 0 else
    match d with
    | .E => 0
    | .N | .W => 2*k
    | .S => 2*k-1

theorem Debut.chart (f : Debut n a) (c : Bool) (d : Dir) (h : Power k)
    (hm : n ≤ 2*k) (ha : a.Fits (quarter k)) :
    Debut (waitTime c k d + n) (Sieve.chart c k d a) := by
  have hf := ha
  have hk := h.pos
  simp only [Box.Fits, quarter] at hf
  cases c <;> cases d <;> simp only [waitTime, Sieve.chart, if_true, Bool.false_eq_true, if_false, zero_add]
  · exact f
  · exact f.move h hm (by omega) (by omega)
  · exact f.mirrorX.move h hm (by simp only [Box.mirrorX]; omega) (by simp only [Box.mirrorX]; omega)
  · exact f.turn h hm ha
  · exact f
  · exact f.mirrorY
  · exact f.mirrorX
  · exact f.mirrorX.mirrorY

end Sieve
