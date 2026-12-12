import Finch.Midpoint

/-!
The one-step dissection. A new point next to a midpoint either
doubles a coarse point, or sees at least two active neighbors.
-/

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G) {s t : Set G} {x y d : G}

theorem even_step (ht : t ⊆ s) :
    dbl x ∈ L.step (scale s ∪ L.mids t) ↔ x ∈ s ∪ L.step t := by
  rw [L.mem_step,L.even_iff,Set.mem_union,L.mem_step]
  by_cases hx : x ∈ s
  · exact iff_of_true (.inl hx) (.inl hx)
  have he : x ∉ t := fun h => hx (ht h)
  have hh : ∀ d, (d ∈ L.dirs ∧ dbl x+d ∈ scale s ∪ L.mids t) ↔
      (d ∈ L.dirs ∧ x+d ∈ t) := by
    intro d
    by_cases hd : d ∈ L.dirs
    · rw [L.odd_iff hd, or_iff_right he]
    · simp [hd]
  simp only [or_iff_right hx,or_iff_right he,hh]

theorem mid_step
    (thin : ∀ x ∈ s, x ∉ t → ∀ d ∈ L.dirs, x+d ∈ s → x+d ∈ t)
    (h : x ∈ L.mids s) : x ∈ L.step (scale s ∪ L.mids t) := by
  obtain ⟨y,hy,d,hd,rfl⟩ := L.mem_mids.mp h
  by_cases old : y ∈ t ∨ y+d ∈ t
  · exact .inl ((L.odd_iff hd).mpr old)
  refine .inr ⟨-d,⟨L.neg hd,.inl ⟨y,hy,by abel⟩⟩,?_⟩
  rintro e ⟨he,⟨z,hz,hq⟩ | hq⟩
  · have eq : dbl y+d = dbl z + -e := by rw [hq]; abel
    rcases L.edges_eq hd (L.neg he) eq with ⟨_,heq⟩ | ⟨rfl,_⟩
    · rw [heq, neg_neg]
    · exact (old (.inr (thin y hy (fun h => old (.inl h)) d hd hz))).elim
  · have hc := L.mid_odd hq
    rw [L.flip _ he,L.flip _ hd,L.even] at hc
    contradiction

theorem new_cases (ht : t ⊆ s) (h : x ∈ L.step (scale s ∪ L.mids t)) :
    x ∈ scale (s ∪ L.step t) ∪ L.mids s := by
  rcases h with (⟨y,hy,rfl⟩ | hm) | ⟨d,⟨hd,hx⟩,hu⟩
  · exact .inl ⟨y,.inl hy,rfl⟩
  · obtain ⟨y,hy,e,he,rfl⟩ := L.mem_mids.mp hm
    exact .inr ((L.mid_iff he).mpr (.inl (ht hy)))
  rcases hx with ⟨y,hy,he⟩ | hm
  · exact .inr (L.mem_mids.mpr ⟨y,hy,-d,L.neg hd,by rw [he]; abel⟩)
  obtain ⟨y,hy,e,he,eq⟩ := L.mem_mids.mp hm
  have hh : -e = d := by
    apply hu
    refine ⟨L.neg he,.inr ?_⟩
    have hc : x + -e = dbl y + -d := by
      calc x + -e = x+d + -e + -d := by abel
           _ = _ := by rw [← eq]; abel
    rw [hc]
    exact (L.mid_iff (L.neg hd)).mpr (.inl hy)
  have hr : x = dbl (y+e) := by
    rw [← hh] at eq
    exact (add_right_cancel (eq.symm.trans (flip_edge y e).symm))
  refine .inl ⟨y+e,?_,hr.symm⟩
  apply (L.even_step ht).mp
  rw [← hr]
  exact .inr ⟨d,⟨hd,.inr hm⟩,hu⟩

theorem step_union (ht : t ⊆ s)
    (thin : ∀ x ∈ s, x ∉ t → ∀ d ∈ L.dirs, x+d ∈ s → x+d ∈ t) :
    L.step (scale s ∪ L.mids t) = scale (s ∪ L.step t) ∪ L.mids s := by
  ext x
  refine ⟨L.new_cases ht,?_⟩
  rintro (⟨y,hy,rfl⟩ | h)
  · exact (L.even_step ht).mpr hy
  · exact L.mid_step thin h

end Finch.Lattice
