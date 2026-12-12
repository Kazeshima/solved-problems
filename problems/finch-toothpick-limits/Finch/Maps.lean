import Finch.Reflect

namespace Finch

open Sieve

/-- Embeddings in the two moving regions of the corner. -/
def up (k : ℤ) (p : Site) : Site := (k+p.1,k+p.2)
def side (k : ℤ) (p : Site) : Site := (k-1+p.2,k-p.1)

theorem up_inj (k : ℤ) : Function.Injective (up k) := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  simp [up]

theorem side_inj (k : ℤ) : Function.Injective (side k) := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  simp [side]
  tauto

variable {k j x y : ℤ}

theorem adjusted (g : Power k) (hm : j ≤ 2*k) (hx : 0 < x)
    (hl : x < k) (hy : 0 < y) :
    C (j+1) x y ↔ C (min (j+1) (2*k)) x y := by
  by_cases hh : j+1 ≤ 2*k
  · rw [min_eq_left hh]
  · rw [min_eq_right (by omega),show j = 2*k by omega,g.base.old_still hx hl hy]

theorem upper_spec (s : Split k j) (hm : j ≤ 2*k) :
    (x,y) ∈ up k '' north j ↔ 0 < x ∧ k < y ∧ C (2*k+j) x y := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨hb,h⟩,eq⟩
    change C j a b at h
    change 0 < b at hb
    have := bounds h
    simp only [up,Prod.mk.injEq] at eq
    refine ⟨by omega,by omega,?_⟩
    rw [s.high (by omega) (by omega), show x-k = a by omega, show y-k = b by omega]
    exact h
  · rintro ⟨hx,hy,h⟩
    exact ⟨(x-k,y-k),⟨by change 0 < y-k; omega,(s.high hx hy).mp h⟩,by simp [up]⟩

theorem side_spec (s : Split k j) (g : Power k) (hm : j ≤ 2*k) :
    (x,y) ∈ side k '' quad (min (j+1) (2*k)) ↔ k ≤ x ∧ 0 < y ∧ y < k ∧ C (2*k+j) x y := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,h⟩,eq⟩
    change C (min (j+1) (2*k)) a b at h
    change 0 < a at ha
    change 0 < b at hb
    have := bounds h
    have := min_le_right (j+1) (2*k)
    simp only [side,Prod.mk.injEq] at eq
    refine ⟨by omega,by omega,by omega,?_⟩
    rw [s.low (by omega) (by omega) (by omega),show k-y = a by omega,
      show x-k+1 = b by omega,adjusted g hm ha (by omega) hb]
    exact h
  · rintro ⟨hx,hy,hu,h⟩
    rw [s.low hx hy hu,adjusted g hm (by omega) (by omega) (by omega)] at h
    exact ⟨(k-y,x-k+1),⟨by change 0 < k-y; omega,by change 0 < x-k+1; omega,h⟩,
      by simp [side]⟩

end Finch
