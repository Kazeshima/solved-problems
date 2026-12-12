import Finch.Parents

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G)

def used (n : ℕ) := {p ∈ L.active n ×ˢ L.dirs | L.Older p.1 p.2}

def kept (n : ℕ) := (L.active n ×ˢ L.dirs) \ L.used n

theorem used_proj (n : ℕ) :
    Prod.fst '' L.used n = L.active n \ {0} := by
  ext x
  constructor
  · rintro ⟨⟨y,d⟩,⟨⟨hy,_⟩,hd⟩,rfl⟩
    exact ⟨hy,L.older_root hd⟩
  · rintro ⟨hx,ho⟩
    obtain ⟨d,h,_⟩ := L.has_parent hx ho
    exact ⟨(x,d),⟨⟨hx,h.1⟩,h.2⟩,rfl⟩

theorem used_inj (n : ℕ) : Set.InjOn Prod.fst (L.used n) := by
  rintro ⟨x,d⟩ ⟨⟨hx,hd⟩,hp⟩ ⟨y,e⟩ ⟨⟨_,he⟩,hq⟩ h
  change x = y at h
  subst y
  have hh := L.has_parent hx (L.older_root hp)
  exact Prod.ext rfl (hh.unique ⟨hd,hp⟩ ⟨he,hq⟩)

theorem kept_edge (n : ℕ) : edge '' L.kept n = L.mids (L.active n) := by
  refine Set.Subset.antisymm (Set.image_mono Set.diff_subset) ?_
  rintro z ⟨⟨x,d⟩,⟨hx,hd⟩,rfl⟩
  by_cases ho : L.Older x d
  · exact ⟨(x+d,-d),⟨⟨L.older_child hx ho,L.neg hd⟩,fun h => L.older_opp ho h.2⟩,flip_edge _ _⟩
  · exact ⟨(x,d),⟨⟨hx,hd⟩,fun h => ho h.2⟩,rfl⟩

theorem kept_inj (n : ℕ) : Set.InjOn edge (L.kept n) := by
  rintro ⟨x,d⟩ ⟨⟨hx,hd⟩,hp⟩ ⟨y,e⟩ ⟨⟨hy,he⟩,hq⟩ h
  rcases L.edges_eq hd he h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rcases L.adjacent_order hx hd hy with ho | ho
    · exact (hp ⟨⟨hx,hd⟩,ho⟩).elim
    · exact (hq ⟨⟨hy,he⟩,ho⟩).elim

theorem incidence (n : ℕ) :
    (L.mids (L.active n)).ncard + (L.active n).ncard =
      (L.active n).ncard * L.dirs.ncard + 1 := by
  have hf := L.active_finite n
  have hu : L.used n ⊆ L.active n ×ˢ L.dirs := fun _ h => h.1
  have hc := Set.ncard_union_eq (Set.disjoint_sdiff_left (s := L.used n)
    (t := L.active n ×ˢ L.dirs)) ((hf.prod L.finite).diff) ((hf.prod L.finite).subset hu)
  rw [Set.diff_union_of_subset hu, Set.ncard_prod] at hc
  change (L.active n).ncard * L.dirs.ncard = (L.kept n).ncard + (L.used n).ncard at hc
  have ha := Set.ncard_diff_singleton_add_one (L.origin n) hf
  rw [← L.used_proj, (Set.ncard_image_iff ((hf.prod L.finite).subset hu)).mpr (L.used_inj n)] at ha
  have hk : (L.kept n).Finite := (hf.prod L.finite).diff
  rw [← L.kept_edge, (Set.ncard_image_iff hk).mpr (L.kept_inj n)]
  omega

end Finch.Lattice
