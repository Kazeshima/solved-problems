import Finch.Split

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G)

theorem one_step : L.active 1 = scale (L.active 0) ∪ L.mids (L.active 0) := by
  have he : scale (L.active 0) ∪ L.mids ∅ = L.active 0 := by
    simp [active,mids,scale,dbl]
  have hs : L.step ∅ = ∅ := by
    ext x
    simp [mem_step,ExistsUnique]
  have h := L.step_union (Set.empty_subset (L.active 0)) (by
    intro x hx _ d hd h
    change x = 0 at hx
    change x+d = 0 at h
    exact (L.no_self hd (by simpa [hx] using h)).elim)
  rw [he,hs,Set.union_empty] at h
  exact h

theorem doubling (n : ℕ) :
    L.active (2*n+1) = scale (L.active n) ∪ L.mids (L.active n) ∧
    L.active (2*n+2) = scale (L.active (n+1)) ∪ L.mids (L.active n) := by
  have aux : ∀ i, L.active (2*i+1) = scale (L.active i) ∪ L.mids (L.active i) := by
    intro i
    induction i with
    | zero => exact L.one_step
    | succ i ih =>
      have hh := L.step_union (s := L.active i) (t := L.active i) (Set.Subset.rfl)
        (fun _ hx hn => (hn hx).elim)
      rw [Set.union_eq_self_of_subset_left L.step_extends] at hh
      have he := L.step_union (s := L.active (i+1)) (t := L.active i)
        L.step_extends (fun _ hx hn _ hd hg => by
          by_contra he
          exact L.apart (n := i) ⟨hx,hn⟩ hd ⟨hg,he⟩)
      change L.step (scale (L.active (i+1)) ∪ L.mids (L.active i)) =
        scale (L.active (i+1) ∪ L.active (i+1)) ∪ L.mids (L.active (i+1)) at he
      rw [Set.union_self] at he
      rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega,active,active,ih,hh]
      exact he
  refine ⟨aux n,?_⟩
  have h := L.step_union (s := L.active n) (t := L.active n) (Set.Subset.rfl)
    (fun _ hx hn => (hn hx).elim)
  rw [Set.union_eq_self_of_subset_left L.step_extends] at h
  rw [show 2*n+2 = 2*n+1+1 by omega,active,aux n]
  exact h

end Finch.Lattice
