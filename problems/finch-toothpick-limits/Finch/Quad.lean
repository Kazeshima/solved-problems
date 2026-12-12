import Finch.Maps

namespace Finch

open Sieve

variable {k j : ℤ}

theorem quad_union (s : Split k j) (g : Power k) (hm : j ≤ 2*k) :
    quad (2*k+j) = quad (2*k) ∪ up k '' north j ∪
      side k '' quad (min (j+1) (2*k)) ∪ mark (k,k) j := by
  ext ⟨x,y⟩
  have hk := g.pos
  simp only [Set.mem_union,upper_spec s hm,side_spec s g hm]
  simp only [mark,quad,Set.mem_setOf_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hy,h⟩
    by_cases h₁ : k < y
    · exact .inl (.inl (.inr ⟨hx,h₁,h⟩))
    by_cases h₂ : x < k
    · exact .inl (.inl (.inl ⟨hx,hy,(s.old hx h₂ hy (by omega)).mp h⟩))
    by_cases h₃ : y < k
    · exact .inl (.inr ⟨by omega,hy,h₃,h⟩)
    rw [show y = k by omega,s.belt_iff (by omega)] at h
    exact .inr ⟨⟨h.1,by omega⟩,h.2⟩
  · rintro (((⟨hx,hy,h⟩ | ⟨hx,hy,h⟩) | ⟨hx,hy,_,h⟩) | ⟨⟨rfl,rfl⟩,h⟩)
    · have := bounds h
      exact ⟨hx,hy,(s.old hx (by omega) hy (by omega)).mpr h⟩
    · exact ⟨hx,by omega,h⟩
    · exact ⟨by omega,hy,h⟩
    · exact ⟨hk,hk,(s.belt_iff le_rfl).mpr ⟨rfl,h⟩⟩

theorem quad_size (s : Split k j) (g : Power k) (hm : j ≤ 2*k) :
    (quad (2*k+j)).ncard = (quad (2*k)).ncard + (north j).ncard +
      (quad (min (j+1) (2*k))).ncard + if 1 ≤ j then 1 else 0 := by
  let A := quad (2*k)
  let B := up k '' north j
  let D := side k '' quad (min (j+1) (2*k))
  have ha : ∀ p ∈ A, p.1 < k ∧ p.2 ≤ k := by
    intro p hp
    have := bounds hp.2.2
    omega
  have hb : ∀ p ∈ B, k < p.2 := by
    rintro ⟨x,y⟩ hp
    exact ((upper_spec s hm).mp hp).2.1
  have hd : ∀ p ∈ D, k ≤ p.1 ∧ p.2 < k := by
    rintro ⟨x,y⟩ hp
    have := (side_spec s g hm).mp hp
    exact ⟨this.1,this.2.2.1⟩
  have h₁ : Disjoint A B := Set.disjoint_left.mpr fun p h he => not_le_of_gt (hb p he) (ha p h).2
  have h₂ : Disjoint (A ∪ B) D := by
    rw [Set.disjoint_left]
    rintro p (h | h) he
    · exact not_le_of_gt (ha p h).1 (hd p he).1
    · exact not_le_of_gt (hb p h) (hd p he).2.le
  have h₃ : Disjoint (A ∪ B ∪ D) (mark (k,k) j) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨rfl,_⟩
    rcases h with (h | h) | h
    · exact (lt_irrefl k) (ha _ h).1
    · exact (lt_irrefl k) (hb _ h)
    · exact (lt_irrefl k) (hd _ h).2
  have fa : A.Finite := quad_finite _
  have fb : B.Finite := (north_finite _).image _
  have fd : D.Finite := (quad_finite _).image _
  rw [quad_union s g hm,Set.ncard_union_eq h₃ ((fa.union fb).union fd) (mark_finite _ _),
    Set.ncard_union_eq h₂ (fa.union fb) fd,Set.ncard_union_eq h₁ fa fb,mark_card]
  unfold A B D
  rw [Set.ncard_image_of_injective _ (up_inj _),Set.ncard_image_of_injective _ (side_inj _)]

end Finch
