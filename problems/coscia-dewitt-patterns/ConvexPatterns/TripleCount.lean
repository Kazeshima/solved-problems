import ConvexPatterns.Collapse

/-! Counting permutations containing a prescribed valley at zero. -/
namespace ConvexPatterns
open List
open scoped Classical
noncomputable section

def prescribed (n x y : ℕ) :=
  ((range n).permutations.toFinset).filter (Triple x y)

variable {m n x y k : ℕ} {p q : List ℕ}

theorem mem_prescribed : p ∈ prescribed n x y ↔ p ~ range n ∧ Triple x y p := by
  simp [prescribed,List.mem_permutations]

theorem prescribe_bij (hn : x::y::q ~ range n) (hx : x ≠ 0) (hy : y ≠ 0) (h₀ : 0 < n) :
    (prescribed n x y).card = q.length.factorial := by
  have hn' := hn.nodup_iff.mpr nodup_range
  have hd := (nodup_cons.mp (nodup_cons.mp hn').2).2
  have hz : 0 ∈ q := by
    have := hn.mem_iff.mpr (mem_range.mpr h₀)
    simpa [Ne.symm hx,Ne.symm hy] using this
  have hcard : (q.permutations.toFinset).card = q.length.factorial := by
    rw [toFinset_card_of_nodup (nodup_permutations q hd),length_permutations]
  have hm : ∀ l, l ∈ q.permutations.toFinset ↔ l ~ q := by
    intro l
    rw [List.mem_toFinset,List.mem_permutations]
  rw [← hcard,eq_comm]
  apply Finset.card_bij (fun p _ => expand x y p)
  · intro p hp
    have ht := (hm p).mp hp
    obtain ⟨l,r,rfl⟩ := append_of_mem (ht.mem_iff.mpr hz)
    rw [mem_prescribed,expand_at x y (ht.nodup_iff.mpr hd)]
    exact ⟨(collect_pair _ _ _ _).trans ((ht.cons y).cons x |>.trans hn),l,r,rfl⟩
  · intro p hp s hs he
    have ht := (hm p).mp hp
    have ht' := (hm s).mp hs
    exact expand_inj (ht.nodup_iff.mpr hd) (ht'.nodup_iff.mpr hd) (ht.mem_iff.mpr hz)
      (ht'.mem_iff.mpr hz) hx he
  · intro p hp
    obtain ⟨ht,l,r,rfl⟩ := mem_prescribed.mp hp
    have hh := (collect_pair x y l r).symm.trans (ht.trans hn.symm)
    have hu := hh.cons_inv.cons_inv
    exact ⟨l++0::r,(hm _).mpr hu,expand_at _ _ (hu.nodup_iff.mpr hd)⟩

theorem prescribed_count (h : extremes m k x y) :
    (prescribed (m+3) x y).card = (m+1).factorial := by
  obtain ⟨hx,hy,hx',hy',hne,_⟩ := h
  have hx₀ := mem_range.mpr hx
  have hy₀ := (mem_erase_of_ne (Ne.symm hne)).mpr (mem_range.mpr hy)
  have he := ((perm_cons_erase hx₀).trans ((perm_cons_erase hy₀).cons x)).symm
  rw [prescribe_bij he hx' hy' (by omega),length_erase_of_mem hy₀,
      length_erase_of_mem hx₀,length_range]
  rfl

theorem prescribed_distinct {a b : ℕ} (h : (x,y) ≠ (a,b)) :
    _root_.Disjoint (prescribed n x y) (prescribed n a b) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨ht,hh⟩ := mem_prescribed.mp hp
  obtain ⟨rfl,rfl⟩ := unique_triple (ht.nodup_iff.mpr nodup_range) hh
    (mem_prescribed.mp hp').2
  contradiction

end
end ConvexPatterns
