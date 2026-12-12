import NextMoment.Inside

/-! Decomposing an edge set into a rooted connected piece and an unrestricted remainder. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

structure Piece (G : Cover V E I) (A : Finset E) (T S : Finset V) (D L : Finset E) : Prop where
  sub : S ⊆ T
  root : D ∈ G.clusters A (insert G.a S)
  rest : L ⊆ G.inside A (T \ S)

theorem split_disjoint (ha : G.a ∉ T) (S : Finset V) : Disjoint (insert G.a S) (T \ S) := by
  intro X h k i hi
  rcases mem_insert.mp (h hi) with rfl|hs
  · exact False.elim (ha (mem_sdiff.mp (k hi)).1)
  · exact False.elim ((mem_sdiff.mp (k hi)).2 hs)

theorem Piece.total (h : G.Piece A T S D L) :
    D ∪ L ⊆ G.inside A (insert G.a T) := by
  obtain ⟨hd,ho,_⟩ := mem_clusters.mp h.root
  have hh : T \ S ⊆ insert G.a T := sdiff_subset.trans (subset_insert ..)
  exact union_subset (sub_inside.mpr ⟨hd,ho.monoV (insert_subset_insert _ h.sub)⟩)
    (h.rest.trans (inside_mono hh))

theorem Piece.apart (h : G.Piece A T S D L) (ha : G.a ∉ T) : Disjoint D L :=
  (mem_clusters.mp h.root).2.1.disjoint (sub_inside.mp h.rest).2 (split_disjoint ha S)

theorem Piece.reach (h : G.Piece A T S D L) (ha : G.a ∉ T) (v : V) :
    G.Reaches (D ∪ L) v ↔ v ∈ insert G.a S :=
  reaches_iff (mem_insert_self ..) (mem_clusters.mp h.root).2.2 (mem_clusters.mp h.root).2.1
    (sub_inside.mp h.rest).2 (split_disjoint ha S) v

theorem Piece.unique (h : G.Piece A T S D L) (ha : G.a ∉ T) (k : G.Piece A T R K M)
    (he : D ∪ L = K ∪ M) : S = R ∧ D = K ∧ L = M := by
  have same : S = R := by
    ext v
    by_cases hn : v = G.a
    · simp [hn,not_mem_mono h.sub ha,not_mem_mono k.sub ha]
    have hr := h.reach ha v
    rw [he,k.reach ha v] at hr
    simpa [hn] using hr.symm
  subst R
  have h₁ := (mem_clusters.mp h.root).2.1
  have h₂ := (sub_inside.mp h.rest).2
  have k₁ := (mem_clusters.mp k.root).2.1
  have k₂ := (sub_inside.mp k.rest).2
  have hD := split_disjoint ha S
  refine ⟨rfl,?_,?_⟩
  · rw [← h₁.recover h₂ hD,he,k₁.recover k₂ hD]
  · have eq : L ∪ D = M ∪ K := by rw [union_comm,he,union_comm]
    rw [← h₂.recover h₁ hD.symm,eq,k₂.recover k₁ hD.symm]

theorem piece_exists (h : K ⊆ G.inside A (insert G.a T)) :
    ∃ S D L, G.Piece A T S D L ∧ D ∪ L = K := by
  classical
  obtain ⟨hs,ho⟩ := sub_inside.mp h
  let S := T.filter (G.Reaches K)
  let U := insert G.a S
  let D := G.inside K U
  let L := G.inside K (T \ S)
  have incl (v : V) (hv : v ∈ insert G.a T) (hr : G.Reaches K v) : v ∈ U := by
    rcases mem_insert.mp hv with h|h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨h,hr⟩))
  have excl (v : V) (hv : v ∈ insert G.a T) (hr : ¬ G.Reaches K v) : v ∈ T \ S := by
    rcases mem_insert.mp hv with h|h
    · subst v
      exact False.elim (hr reaches_self)
    · exact mem_sdiff.mpr ⟨h,fun he => hr (mem_filter.mp he).2⟩
  have he : D ∪ L = K := by
    apply Subset.antisymm (union_subset inside_sub inside_sub)
    intro i hi
    have hh := ho i hi
    by_cases hp : G.Reaches K (G.l i)
    · exact mem_union_left _ (mem_inside.mpr
        ⟨hi,incl _ hh.1 hp,incl _ hh.2 ((reaches_step hi).mp hp)⟩)
    · exact mem_union_right _ (mem_inside.mpr
        ⟨hi,excl _ hh.1 hp,excl _ hh.2 (mt (reaches_step hi).mpr hp)⟩)
  have conn : G.Conn U D := by
    intro p hp v hv
    have hr : G.Reaches K v := by
      rcases mem_insert.mp hv with h|h
      · exact h.symm ▸ reaches_self
      · exact (mem_filter.mp h).2
    let q (j : V) := j ∈ U ∧ p j
    have hq : ∀ i ∈ K, q (G.l i) ↔ q (G.r i) := by
      intro i hi
      rw [← he] at hi
      rcases mem_union.mp hi with hi|hi
      · have hk := (mem_inside.mp hi).2
        simp [q,hk.1,hk.2,hp i hi]
      · have hk := (mem_inside.mp hi).2
        have ha : G.a ∉ T \ S := by simp [S,reaches_self]
        have dis : Disjoint U (T \ S) := disjoint_insert_left.mpr ⟨ha,disjoint_sdiff⟩
        simp [q,disjoint_right.mp dis hk.1,disjoint_right.mp dis hk.2]
    have ha : G.a ∈ U := mem_insert_self ..
    simpa [q,ha,hv] using hr q hq
  exact ⟨S,D,L,⟨filter_subset ..,mem_clusters.mpr ⟨inside_sub.trans hs,inside_on,conn⟩,
    sub_inside.mpr ⟨inside_sub.trans hs,inside_on⟩⟩,he⟩

end Cover
end
end NextMoment
