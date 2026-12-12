import NextMoment.RootPrice

/-! In a connected cycle every cut has an even number of crossing edges. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

theorem vertex_sum (ho : G.On U D) (f : V → ℕ) :
    (∑ v ∈ U, (G.star D v).card * f v) =
      ∑ i ∈ D, (f (G.l i) + f (G.r i)) := by
  have val (u : V) :
      (G.star D u).card * f u =
      ∑ i ∈ D, ((if G.l i = u then f u else 0) + if G.r i = u then f u else 0) := by
    have hh := sum_boole (α := ℕ) (G.Touch u) D
    rw [Nat.cast_id] at hh
    unfold star
    rw [← hh,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases h : G.l i = u <;> simp [Touch,h]
    · simp [← h,G.loopless i,(G.loopless i).symm]
  simp_rw [val]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos (ho i hi).1,if_pos (ho i hi).2]

open scoped Classical in
def crossing (G : Cover V E I) (D : Finset E) (p : V → Prop) :=
  D.filter fun i => ¬(p (G.l i) ↔ p (G.r i))

theorem mem_crossing (p : V → Prop) :
    e ∈ G.crossing D p ↔ e ∈ D ∧ ¬(p (G.l e) ↔ p (G.r e)) := by
  classical
  exact mem_filter

theorem crossing_even (ho : G.On U D) (p : V → Prop)
    (ht : ∀ v ∈ U, (G.star D v).card = 2) :
    (G.crossing D p).card % 2 = 0 := by
  classical
  let f (v) : ℕ := if p v then 1 else 0
  have eq := vertex_sum ho f
  have es (i : E) (_ : i ∈ D) :
      f (G.l i) + f (G.r i) =
      2 * (f (G.l i) * f (G.r i)) + if ¬(p (G.l i) ↔ p (G.r i)) then 1 else 0 := by
    by_cases h : p (G.l i) <;> by_cases k : p (G.r i) <;> simp [f,h,k]
  have ev (v : V) (hv : v ∈ U) : (G.star D v).card * f v = 2 * f v := by rw [ht v hv]
  rw [sum_congr rfl ev,sum_congr rfl es,sum_add_distrib,← mul_sum,← mul_sum,sum_boole (α := ℕ) (fun i => ¬(p (G.l i) ↔ p (G.r i))) D,
    Nat.cast_id] at eq
  unfold crossing
  omega

theorem crossing_pos (h : G.Failed U D) (p : V → Prop) (h0 : ¬p G.a)
    (he : ∃ v ∈ U, p v) : (G.crossing D p).Nonempty := by
  classical
  by_contra ht
  obtain ⟨v,hv,hp⟩ := he
  apply h0
  apply (h.conn p _ v hv).mpr hp
  exact fun i hi => Classical.byContradiction
    fun t => ht ⟨i,(mem_crossing p).mpr ⟨hi,t⟩⟩

theorem no_branch (h : G.Failed U D) (ht : ∀ v ∈ U, (G.star D v).card = 2)
    (hu : u ∈ U) (hne : u ≠ G.a) (p : V → Prop) (b : G.Branch U D u p) : False := by
  have sub : G.crossing D p ⊆ G.star D u := by
    intro i hi
    obtain ⟨hd,hp⟩ := (mem_crossing p).mp hi
    exact mem_star.mpr ⟨hd,by
      by_contra hn
      exact hp (b.cut _ hd (not_or.mp hn).1 (not_or.mp hn).2)⟩
  have hp := card_pos.mpr (crossing_pos h p b.root b.elem)
  have he := crossing_even h.edges p ht
  have eq := eq_of_subset_of_card_le sub (by rw [ht u hu]; omega)
  let q (v : V) := v = u ∨ p v
  obtain ⟨i,hi⟩ := crossing_pos h q (not_or.mpr ⟨hne.symm,b.root⟩) ⟨u,hu,Or.inl rfl⟩
  obtain ⟨hd,hq⟩ := (mem_crossing q).mp hi
  have hn : i ∈ G.star D u := by
    apply mem_star.mpr
    refine ⟨hd,?_⟩
    by_contra hn
    obtain ⟨hl,hr⟩ := not_or.mp hn
    exact hq (by simpa [q,hl,hr] using b.cut _ hd hl hr)
  have no := ((mem_crossing p).mp (eq.symm ▸ hn)).2
  rcases (mem_star.mp hn).2 with hl|hr
  · have hr := (G.loopless i).symm.trans_eq hl
    simp [q,hl,hr,b.keep] at no hq
    tauto
  · have hl := (G.loopless i).trans_eq hr
    simp [q,hl,hr,b.keep] at no hq
    tauto

end Cover
end
end NextMoment
