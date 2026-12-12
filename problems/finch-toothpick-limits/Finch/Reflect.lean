import Finch.Centers

namespace Finch

open Sieve

theorem sites_union (n : ℤ) :
    sites n = north n ∪ mirrorY '' north n ∪ mark (0,0) n := by
  ext ⟨x,y⟩
  constructor
  · intro h
    change C n x y at h
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · exact .inl (.inl ⟨hy,h⟩)
    · by_cases hx : x = 0
      · subst x
        exact .inr ⟨rfl,(origin n).mp h⟩
      · exact (axisX n hx h).elim
    · exact .inl (.inr ⟨(x,-y),⟨by change 0 < -y; omega,(symmY _ _ _).mpr h⟩,by simp [mirrorY]⟩)
  · rintro ((⟨_,h⟩ | ⟨⟨a,b⟩,⟨_,h⟩,eq⟩) | ⟨eq,ht⟩)
    · exact h
    · simp only [mirrorY,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact (symmY n a b).mpr h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (origin n).mpr ht

theorem mirror_card {s : Set Site} {f : Site → Site} {z : Site} (t : ℤ)
    (hs : s.Finite) (hi : Function.Injective f) (proj : Site → ℤ)
    (hp : ∀ x ∈ s, 0 < proj x) (hf : ∀ x, proj (f x) = -proj x)
    (hz : proj z = 0) :
    (s ∪ f '' s ∪ mark z t).ncard = 2*s.ncard + if 1 ≤ t then 1 else 0 := by
  have ha : Disjoint s (f '' s) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    have hg := hp _ h
    rw [hf] at hg
    have := hp _ hx
    omega
  have hb : Disjoint (s ∪ f '' s) (mark z t) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨rfl,_⟩
    rcases h with h | ⟨x,hx,rfl⟩
    · have := hp _ h
      omega
    · have := hp _ hx
      rw [hf] at hz
      omega
  rw [Set.ncard_union_eq hb (hs.union (hs.image _)) (mark_finite _ _),
    Set.ncard_union_eq ha hs (hs.image _), Set.ncard_image_of_injective _ hi,mark_card]
  omega

theorem north_card (n : ℤ) :
    (north n).ncard = 2*(quad n).ncard + if 2 ≤ n then 1 else 0 := by
  rw [north_union,mirror_card _ (quad_finite n) mirrorX_inj Prod.fst
    (fun _ h => h.1) (fun _ => rfl) rfl]
  split <;> split <;> omega

theorem sites_card (n : ℤ) :
    (sites n).ncard = 4*(quad n).ncard + (if 2 ≤ n then 2 else 0) + if 1 ≤ n then 1 else 0 := by
  rw [sites_union,mirror_card _ (north_finite n) mirrorY_inj Prod.snd
    (fun _ h => h.1) (fun _ => rfl) rfl,north_card]
  split <;> split <;> omega

end Finch
