import Finch.Lattice

namespace Finch.Lattice

variable {G : Type} [AddCommGroup G] (L : Lattice G) {n m : ℕ} {x d e : G}

def New (n : ℕ) (x : G) := x ∈ L.active (n+1) ∧ x ∉ L.active n

theorem New.same {L : Lattice G} (h : L.New n x) (g : L.New m x) : n = m := by
  by_contra ht
  rcases Nat.lt_or_gt_of_ne ht with lt | gt
  · exact g.2 (L.active_mono lt h.1)
  · exact h.2 (L.active_mono gt g.1)

theorem fresh_pred (h : L.New (n+1) x) (hd : d ∈ L.dirs)
    (hp : x+d ∈ L.active (n+1)) : L.New n (x+d) := by
  obtain ⟨e,_,he⟩ := L.fresh_parent h.1 h.2
  refine ⟨hp, fun ht => h.2 ?_⟩
  apply L.mem_step.mpr
  refine .inr ⟨d,⟨hd,ht⟩,?_⟩
  rintro f ⟨hf,hf'⟩
  exact (he f ⟨hf,L.step_extends hf'⟩).trans (he d ⟨hd,hp⟩).symm

theorem generation_color (h : L.New n x) : L.color x = decide (n%2 = 0) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨d,⟨hd,hx⟩,_⟩ := L.fresh_parent h.1 h.2
    have hc := L.flip x hd
    change x+d = 0 at hx
    have he := L.even 0
    simp [dbl] at he
    rw [hx, he] at hc
    cases hv : L.color x <;> simp [hv] at hc ⊢
  | succ n ih =>
    obtain ⟨d,⟨hd,hx⟩,_⟩ := L.fresh_parent h.1 h.2
    have hc := ih (L.fresh_pred h hd hx)
    rw [L.flip _ hd] at hc
    by_cases hw : n%2 = 0
    · simp [hw, show (n+1)%2 ≠ 0 by omega] at hc ⊢
      exact hc
    · simp [hw, show (n+1)%2 = 0 by omega] at hc ⊢
      exact hc

theorem apart (h : L.New n x) (hd : d ∈ L.dirs) : ¬L.New n (x+d) := by
  intro g
  have hc := L.generation_color g
  rw [L.flip _ hd, L.generation_color h] at hc
  simp at hc

theorem first_time (h : x ∈ L.active n) (ho : x ≠ 0) : ∃ i < n, L.New i x := by
  induction n with
  | zero => exact (ho h).elim
  | succ n ih =>
    by_cases hx : x ∈ L.active n
    · obtain ⟨i,hi,hu⟩ := ih hx
      exact ⟨i,by omega,hu⟩
    · exact ⟨n,by omega,h,hx⟩

end Finch.Lattice
