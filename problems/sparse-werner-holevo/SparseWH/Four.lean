import SparseWH.Combine

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Sparsity refinement of the two assembly lemmas and the cover proofs
in WernerHolevo.Assemble and WernerHolevo.Schedule. -/

variable {V I : Type} [Fintype V] [Fintype I]

theorem assemble_four (P : I → Packet V) (hn : Fintype.card V ≠ 0)
    (cover : ∀ a b, ∃ i, (P i).covers a b)
    (card : 4 * Fintype.card I = Fintype.card V + 1) : Witness V 4 := by
  apply combine (R := fun _ => Bool × Fin (Fintype.card V))
    (fun i => (P i).table hn) (fun i => packet_four _ _) cover
  simp
  rw [← card]
  ring

theorem assemble_four_diag (P : I → Packet V) (hn : Fintype.card V ≠ 0)
    (cover : ∀ a b, a ≠ b → ∃ i, (P i).covers a b)
    (card : 4 * Fintype.card I + 1 = Fintype.card V) : Witness V 4 := by
  apply finish (diagonal V hn) (fun i => (P i).table hn)
    (fun i => (thin_diagonal hn i).mono (by decide)) (fun i => packet_four _ _)
  · intro a b
    by_cases h : a=b
    · exact Or.inl h
    exact Or.inr (cover a b h)
  simp
  rw [← card]
  ring

theorem schedule_four {R : I → Route (Points I)} (h : Schedule R) :
    Witness (Sites (Points I)) 4 := by
  choose P hP using fun i => (R i).tracked (h.full i)
  apply assemble_four_diag P (by simp [Sites])
  · rintro (_|⟨⟨i,x⟩,u⟩) (_|⟨⟨j,y⟩,v⟩) hne
    · exact (hne rfl).elim
    · exact ⟨j,by simpa only [h.hole] using (hP j).tip y v⟩
    · exact ⟨i,Packet.covers_symm (by simpa only [h.hole] using (hP i).tip x u)⟩
    by_cases hij : i = j
    · subst j
      refine ⟨i, ?_⟩
      rw [← h.hole i x, ← h.hole i y]
      exact (hP i).body x y u v (by simpa only [h.hole,ne_eq,Option.some.injEq] using hne)
    obtain ⟨k,hk⟩ := h.all (i,x) (j,y) hij
    exact ⟨k,(hP k).both hk u v⟩
  simp [Sites,Points]
  ring

theorem schedule_plus_four {R : I → Route (Option (Points I))} {e : Points I ≃ Points I}
    (h : SchedulePlus R e) (hi : 3 ≤ Fintype.card I) : Witness (EndRound.V I) 4 := by
  choose P hP using fun i => (R i).tracked (h.full i)
  obtain ⟨L,hL⟩ := EndRound.exists_last e hi
  let Q : Option I → Packet (EndRound.V I) := fun j => j.elim L P
  apply assemble_four Q (by simp [EndRound.V,Sites])
  · rintro (_|⟨(_|⟨i,x⟩),u⟩) (_|⟨(_|⟨j,y⟩),v⟩)
    · exact ⟨none,hL.loop _⟩
    · exact ⟨none,hL.pole none (some v)⟩
    · exact ⟨some j,by simpa only [h.hole] using (hP j).tip y v⟩
    · exact ⟨none,hL.pole (some u) none⟩
    · exact ⟨none,hL.pole (some u) (some v)⟩
    · obtain ⟨k,hk⟩ := h.pole (j,y)
      exact ⟨some k,(hP k).both hk u v⟩
    · exact ⟨some i,Packet.covers_symm (by simpa only [h.hole] using (hP i).tip x u)⟩
    · obtain ⟨k,hk⟩ := h.pole (i,x)
      exact ⟨some k,(hP k).both (Route.link_comm hk) u v⟩
    by_cases hij : i=j
    · subst j
      rw [← h.hole i x, ← h.hole i y]
      by_cases he : ((R i).hole x,u) = ((R i).hole y,v)
      · rw [he]
        exact ⟨none,hL.loop _⟩
      exact ⟨some i,(hP i).body _ _ _ _ he⟩
    rcases h.all (i,x) (j,y) hij with ⟨l,a,b,hab,ha,hb⟩|⟨l,hl⟩
    · rw [← ha,← hb]
      exact ⟨none,hL.pair l a b hab u v⟩
    exact ⟨some l,(hP l).both hl u v⟩
  simp [EndRound.V,Sites,Points]
  ring

end SparseWH
