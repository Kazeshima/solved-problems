import ConvexGrowth.Walk

/-! The marker width estimate counts crossings on the path and
all oriented cycles simultaneously. -/
namespace ConvexGrowth
open List

def cross (t x y : ℕ) := up t x y + down t x y

def closedWidth (t : ℕ) (p : List ℕ) := walk (cross t) (p.headD 0) p

def width (t z : ℕ) (p : List ℕ) (cycles : List (List ℕ)) :=
  walk (cross t) z p + (cycles.map (closedWidth t)).sum

def BlockedCycles (t b : ℕ) (cycles : List (List ℕ)) :=
  ∀ c ∈ cycles, Blocked t b (c.headD 0) c

variable {p q : List ℕ} {t b z x y : ℕ} {cycles : List (List ℕ)}

theorem walk_cross (t z : ℕ) (p : List ℕ) :
    walk (cross t) z p = walk (up t) z p + walk (down t) z p := by
  induction p with
  | nil => simp [walk]
  | cons x p ih =>
    simp only [walk,cross,ih]
    omega

theorem closed_le (hb : BlockedCycles t b cycles) :
    (cycles.map (closedWidth t)).sum ≤ 2 * strip t b cycles.flatten := by
  induction cycles with
  | nil => simp
  | cons p l ih =>
    have hh := ih (fun q hq => hb q (by simp [hq]))
    have h := down_le_strip (hb p (by simp))
    have hw := walk_balance t (p.headD 0) p
    have hc : p.headD (p.headD 0) = p.headD 0 := by cases p <;> rfl
    rw [hc] at hw
    simp only [map_cons,sum_cons,flatten_cons,strip_append,closedWidth,walk_cross]
    omega

theorem width_bound (hb : Blocked t b z p) (hc : BlockedCycles t b cycles)
    (hu : (p ++ cycles.flatten).Nodup) :
    width t z p cycles ≤ 2*(b-t)+1 := by
  have hh := down_le_strip hb
  have hl := closed_le hc
  have hs := strip_le (t:=t) (b:=b) hu
  rw [strip_append] at hs
  have hw := walk_balance t z p
  have hf : low t (p.headD z) ≤ 1 := by unfold low; split <;> omega
  rw [width,walk_cross]
  omega

theorem marker_width {M e : ℕ} (ht : t=e-M)
    (hb : Blocked t (e+M) z p) (hc : BlockedCycles t (e+M) cycles)
    (hu : (p ++ cycles.flatten).Nodup) : width t z p cycles ≤ 4*M+1 := by
  have := width_bound hb hc hu
  omega

end ConvexGrowth
