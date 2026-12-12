import Dyadic.Power
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Prod

namespace Finch

open Sieve

abbrev Site := ℤ × ℤ

def sites (n : ℤ) := {p : Site | C n p.1 p.2}
def north (n : ℤ) := {p : Site | 0 < p.2 ∧ C n p.1 p.2}
def quad (n : ℤ) := {p : Site | 0 < p.1 ∧ 0 < p.2 ∧ C n p.1 p.2}

/-- Toothpick totals, counting centers in the original two-orientation rule. -/
noncomputable def T (n : ℕ) := (sites n).ncard

theorem toothpick_count (n : ℕ) : T n =
    {p : Site | (Toothpick.ordinary n p.1 p.2).vertical ∨
      (Toothpick.ordinary n p.1 p.2).horizontal}.ncard := by
  simp only [T,sites,original]

theorem sites_finite (n : ℤ) : (sites n).Finite := by
  apply ((Set.finite_Icc (-n) n).prod (Set.finite_Icc (-n) n)).subset
  rintro ⟨x,y⟩ h
  have hb := bounds (x := x) (y := y) (n := n) h
  simp only [Set.mem_prod,Set.mem_Icc]
  omega

theorem north_finite (n : ℤ) : (north n).Finite :=
  (sites_finite n).subset fun _ h => h.2

theorem quad_finite (n : ℤ) : (quad n).Finite :=
  (sites_finite n).subset fun _ h => h.2.2

def mark (z : Site) (t : ℤ) := {p : Site | p = z ∧ 1 ≤ t}

theorem mark_finite (z : Site) (t : ℤ) : (mark z t).Finite :=
  (Set.finite_singleton z).subset fun _ h => h.1

theorem mark_card (z : Site) (t : ℤ) : (mark z t).ncard = if 1 ≤ t then 1 else 0 := by
  split
  next ht => simp [mark,ht]
  next ht => simp [mark,ht]

def mirrorX (p : Site) : Site := (-p.1,p.2)
def mirrorY (p : Site) : Site := (p.1,-p.2)

theorem mirrorX_inj : Function.Injective mirrorX := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  simp [mirrorX]

theorem mirrorY_inj : Function.Injective mirrorY := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  simp [mirrorY]

theorem north_union (n : ℤ) :
    north n = quad n ∪ mirrorX '' quad n ∪ mark (0,1) (n-1) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hy,h⟩
    change 0 < y at hy
    change C n x y at h
    rcases lt_trichotomy 0 x with hx | rfl | hx
    · exact .inl (.inl ⟨hx,hy,h⟩)
    · rw [axisY _ hy] at h
      exact .inr ⟨by rw [h.1],by omega⟩
    · exact .inl (.inr ⟨(-x,y),⟨by change 0 < -x; omega,hy,(symmX _ _ _).mpr h⟩,by simp [mirrorX]⟩)
  · rintro ((⟨_,h⟩ | ⟨⟨a,b⟩,⟨_,hb,h⟩,eq⟩) | ⟨eq,ht⟩)
    · exact h
    · simp only [mirrorX,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨hb,(symmX n a b).mpr h⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨by decide,(axisY n (by decide : (0:ℤ)<1)).mpr ⟨rfl,by omega⟩⟩

end Finch
