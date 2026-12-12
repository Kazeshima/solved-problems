import Dyadic.Power

/-!
Rectangular faces of the length-two pattern. A box has integer
corner coordinates. Each interior vertical or horizontal unit edge
is absent, and every boundary unit edge is present.
-/

namespace Sieve

open Toothpick

def V (n x y : ℤ) := if (x+y)%2 = 0 then C n x y else C n x (y+1)
def H (n x y : ℤ) := if (x+y)%2 = 1 then C n x y else C n (x+1) y

theorem V_geom (n : ℕ) (x y : ℤ) :
    V n x y ↔ (ordinary n x y).vertical ∨ (ordinary n x (y+1)).vertical := by
  by_cases he : (x+y)%2 = 0
  · simp [V, C, ordinary_eq, encoded, he, show (x+(y+1))%2 ≠ 0 by omega]
  · simp [V, C, ordinary_eq, encoded, he, show (x+(y+1))%2 = 0 by omega]

theorem H_geom (n : ℕ) (x y : ℤ) :
    H n x y ↔ (ordinary n x y).horizontal ∨ (ordinary n (x+1) y).horizontal := by
  by_cases ho : (x+y)%2 = 1
  · simp [H, C, ordinary_eq, encoded, ho, show (x+1+y)%2 ≠ 1 by omega]
  · simp [H, C, ordinary_eq, encoded, ho, show (x+1+y)%2 = 1 by omega]

structure Box where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
  deriving DecidableEq

namespace Box

def w (a : Box) := a.r-a.l
def h (a : Box) := a.t-a.b
def Proper (a : Box) := a.l < a.r ∧ a.b < a.t

/-- Containment of a unit cell indexed by its lower left corner. -/
def Has (a : Box) (x y : ℤ) := a.l ≤ x ∧ x < a.r ∧ a.b ≤ y ∧ y < a.t

def Fits (a z : Box) := z.l ≤ a.l ∧ a.r ≤ z.r ∧ z.b ≤ a.b ∧ a.t ≤ z.t

def Allowed (a : Box) :=
  Power a.w ∧ Power a.h ∧ (a.w ≤ 2 ∨ a.h ≤ 2)

theorem Allowed.area {a : Box} (h : a.Allowed) : Power (a.w*a.h) := h.1.mul h.2.1

theorem Has.monotone {a z : Box} {x y : ℤ} (h : a.Has x y) (hf : a.Fits z) :
    z.Has x y := by unfold Has Fits at *; omega

theorem Fits.trans {a b c : Box} (h : a.Fits b) (g : b.Fits c) : a.Fits c := by
  unfold Fits at *
  omega

end Box

structure Face (n : ℤ) (a : Box) : Prop where
  proper : a.Proper
  v : ∀ {x y}, a.l ≤ x → x ≤ a.r → a.b ≤ y → y < a.t →
    (V n x y ↔ x = a.l ∨ x = a.r)
  h : ∀ {x y}, a.l ≤ x → x < a.r → a.b ≤ y → y ≤ a.t →
    (H n x y ↔ y = a.b ∨ y = a.t)

theorem face_geom (n : ℕ) (a : Box) :
    Face n a ↔ a.Proper ∧
      (∀ x y, a.l ≤ x → x ≤ a.r → a.b ≤ y → y < a.t →
        ((ordinary n x y).vertical ∨ (ordinary n x (y+1)).vertical ↔ x = a.l ∨ x = a.r)) ∧
      (∀ x y, a.l ≤ x → x < a.r → a.b ≤ y → y ≤ a.t →
        ((ordinary n x y).horizontal ∨ (ordinary n (x+1) y).horizontal ↔ y = a.b ∨ y = a.t)) := by
  simp only [← V_geom, ← H_geom]
  exact ⟨fun h => ⟨h.proper,@h.v,@h.h⟩, fun h => ⟨h.1,fun {_ _} => h.2.1 _ _,fun {_ _} => h.2.2 _ _⟩⟩

theorem Face.unique {n : ℤ} {a z : Box} (ha : Face n a) (hz : Face n z)
    {x y : ℤ} (ca : a.Has x y) (cz : z.Has x y) : a = z := by
  unfold Box.Has at ca cz
  have B : ∀ {i}, a.l ≤ i → i ≤ a.r → z.l ≤ i → i ≤ z.r →
      (i = a.l ∨ i = a.r ↔ i = z.l ∨ i = z.r) := by
    intro i h₁ h₂ h₃ h₄
    exact (ha.v (y := y) h₁ h₂ (by omega) (by omega)).symm.trans
      (hz.v h₃ h₄ (by omega) (by omega))
  have D : ∀ {j}, a.b ≤ j → j ≤ a.t → z.b ≤ j → j ≤ z.t →
      (j = a.b ∨ j = a.t ↔ j = z.b ∨ j = z.t) := by
    intro j h₁ h₂ h₃ h₄
    exact (ha.h (x := x) (by omega) (by omega) h₁ h₂).symm.trans
      (hz.h (by omega) (by omega) h₃ h₄)
  have hl : a.l = z.l := by
    by_cases h : a.l ≤ z.l
    · have := B (i := z.l) h (by omega) (by omega) (by omega)
      omega
    · have := B (i := a.l) (by omega) (by omega) (by omega) (by omega)
      omega
  have hr : a.r = z.r := by
    by_cases h : a.r ≤ z.r
    · have := B (i := a.r) (by omega) (by omega) (by omega) h
      omega
    · have := B (i := z.r) (by omega) (by omega) (by omega) (by omega)
      omega
  have hb : a.b = z.b := by
    by_cases h : a.b ≤ z.b
    · have := D (j := z.b) h (by omega) (by omega) (by omega)
      omega
    · have := D (j := a.b) (by omega) (by omega) (by omega) (by omega)
      omega
  have ht : a.t = z.t := by
    by_cases h : a.t ≤ z.t
    · have := D (j := a.t) (by omega) (by omega) (by omega) h
      omega
    · have := D (j := z.t) (by omega) (by omega) (by omega) (by omega)
      omega
  cases a
  cases z
  simp only [Box.mk.injEq]
  exact ⟨hl,hr,hb,ht⟩

end Sieve
