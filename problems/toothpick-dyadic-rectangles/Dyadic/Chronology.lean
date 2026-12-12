import Dyadic.ArmTime
import Dyadic.Crosses

/-! A cumulative clock on the four-way dissection gives the first
appearance of every face, including its position and orientation. -/

namespace Sieve

def clock (c : Bool) (r : ℕ) (u : List Dir) (d : Dir) (i : ℕ) : ℤ :=
  match u with
  | [] => armTime c (2^r) (2^i) d
  | e::v => waitTime c (2^r) e + clock false (r-1) v d i

variable {r i : ℕ} {u : List Dir} {n : ℤ}

theorem first_locate (c : Bool) (d : Dir) (h : u.length+i < r) :
    Debut (clock c r u d i) (locate c r u d i) := by
  induction r generalizing u c with
  | zero => omega
  | succ r ih =>
    cases u with
    | nil =>
      rw [locate, clock]
      exact first_part c d (power _) (power _) (scale_bound (by simpa using h))
    | cons e v =>
      simp only [List.length_cons] at h
      have hv : v.length+i < r := by omega
      obtain ⟨f,g⟩ := locate_spec false d hv
      have t := ih false hv
      have hh := (t.iff _).mp f
      change clock false r v d i ≤ 2*(2*2^r) at hh
      change Box.Fits _ (quarter (2*2^r)) at g
      rw [← rank_step] at hh g
      rw [locate, clock, Nat.add_sub_cancel]
      exact t.chart c e (power _) hh g

/-- All faces at every stage, with a choice of any enclosing checkpoint. -/
theorem chronology (hr : n ≤ 2*2^r) (a : Box) :
    Face n a ↔ ∃ (u : List Dir) (d : Dir) (i : ℕ),
      u.length+i < r ∧ clock true r u d i ≤ n ∧ locate true r u d i = a := by
  constructor
  · intro f
    obtain ⟨u,d,i,h,rfl⟩ := (dyadic_exact r _).mp (f.persist hr)
    exact ⟨u,d,i,h,((first_locate true d h).iff _).mp f,rfl⟩
  · rintro ⟨u,d,i,h,ht,rfl⟩
    exact ((first_locate true d h).iff _).mpr ht

/-- Clocks and locations are consistent across all choices of enclosing rank. -/
theorem clock_consistent {s j : ℕ} {v : List Dir} {d e : Dir}
    (hu : u.length+i < r) (hv : v.length+j < s)
    (he : locate true r u d i = locate true s v e j) :
    clock true r u d i = clock true s v e j := by
  have a := first_locate true d hu
  have b := first_locate true e hv
  rw [he] at a
  exact le_antisymm ((a.iff _).mp b.now) ((b.iff _).mp a.now)

end Sieve
