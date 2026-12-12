import Finch.Generation

namespace Finch

variable {G : Type} [AddCommGroup G]

def scale (s : Set G) : Set G := dbl '' s

def edge (p : G × G) := dbl p.1 + p.2

theorem flip_edge (x d : G) : dbl (x+d) + -d = dbl x+d := by
  unfold dbl
  abel

namespace Lattice

variable (L : Lattice G) {s t : Set G} {x y d e : G}

def mids (s : Set G) : Set G := edge '' (s ×ˢ L.dirs)

theorem mem_mids : x ∈ L.mids s ↔ ∃ y ∈ s, ∃ d ∈ L.dirs, dbl y+d = x := by
  constructor
  · rintro ⟨⟨y,d⟩,⟨hy,hd⟩,he⟩
    exact ⟨y,hy,d,hd,he⟩
  · rintro ⟨y,hy,d,hd,he⟩
    exact ⟨(y,d),⟨hy,hd⟩,he⟩

theorem mid_odd (h : x ∈ L.mids s) : L.color x = true := by
  obtain ⟨y,_,d,hd,rfl⟩ := L.mem_mids.mp h
  rw [L.flip _ hd, L.even]
  rfl

theorem scaled_disjoint (s t : Set G) : Disjoint (scale s) (L.mids t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,_,rfl⟩ h
  have hh := L.mid_odd h
  rw [L.even] at hh
  contradiction

theorem edges_eq (hd : d ∈ L.dirs) (he : e ∈ L.dirs)
    (h : dbl x+d = dbl y+e) : x = y ∧ d = e ∨ y = x+d ∧ e = -d := by
  rcases L.separate hd he h with h₁ | h₂
  · subst e
    exact .inl ⟨L.inject (add_right_cancel h),rfl⟩
  · have ee : e = -d := by rw [h₂, neg_neg]
    subst e
    refine .inr ⟨L.inject ?_,rfl⟩
    apply add_right_cancel (b := -d)
    rw [flip_edge, h]

theorem mid_iff (hd : d ∈ L.dirs) : dbl x+d ∈ L.mids s ↔ x ∈ s ∨ x+d ∈ s := by
  rw [L.mem_mids]
  constructor
  · rintro ⟨y,hy,e,he,eq⟩
    rcases L.edges_eq hd he eq.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl hy
    · exact .inr hy
  · rintro (hx | h)
    · exact ⟨x,hx,d,hd,rfl⟩
    · exact ⟨x+d,h,-d,L.neg hd,flip_edge _ _⟩

theorem even_iff : dbl x ∈ scale s ∪ L.mids t ↔ x ∈ s := by
  constructor
  · rintro (⟨y,hy,he⟩ | h)
    · rwa [← L.inject he]
    · have h₁ := L.mid_odd h
      rw [L.even] at h₁
      contradiction
  · exact fun h => .inl ⟨x,h,rfl⟩

theorem odd_iff (hd : d ∈ L.dirs) :
    dbl x+d ∈ scale s ∪ L.mids t ↔ x ∈ t ∨ x+d ∈ t := by
  rw [Set.mem_union,L.mid_iff hd,or_iff_right]
  rintro ⟨y,_,he⟩
  have hc := L.even y
  rw [he,L.flip _ hd,L.even] at hc
  contradiction

end Lattice
end Finch
