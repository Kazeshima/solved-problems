import SparseWH.BoxFacts

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

def z (D : Family) (i j : Idx) (x y : V) := D.U i x y * conj (D.U j x y)

theorem z_symm (D : Family) (i j : Idx) (x y : V) : D.z i j x y = D.z i j y x := by
  simp only [z,(D.good i).symm x y,(D.good j).symm x y]

theorem z_zero (h : j ∉ D.S a b) : D.z i j a b=0 := by simp [z,D.zero h]

theorem z_ne (h : i ∈ D.S a b) (h' : j ∈ D.S a b) : D.z i j a b ≠ 0 :=
  mul_ne_zero ((D.mem _ _ _).mp h) ((map_ne_zero _).mpr ((D.mem _ _ _).mp h'))

theorem Box.gram (p : D.Box i a b c d e) (hne : i ≠ j) :
    D.z i j a a + 2 * (D.z i j b d + D.z i j b e + D.z i j c d + D.z i j c e) = 0 := by
  have he := D.rows i j hne
  have cut (x : V) : ∑ y, D.z i j x y = ∑ y ∈ D.N i x, D.z i j x y := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro y _ h
    have hz : i ∉ D.S x y := mt D.flip h
    simp [z,D.zero hz]
  change ∑ x, ∑ y, D.z i j x y = 0 at he
  simp_rw [cut] at he
  rw [p.sum,p.center,p.left,p.right,p.low,p.high] at he
  simp only [sum_singleton,sum_insert (by simpa using p.de : d ∉ ({e} : Finset V)),
    sum_insert (by simpa using p.bc : b ∉ ({c} : Finset V))] at he
  rw [D.z_symm i j d b,D.z_symm i j d c,D.z_symm i j e b,D.z_symm i j e c] at he
  linear_combination he

theorem Box.reverse (p : D.Box i a b c d e) : D.Box i a b c e d := by
  refine ⟨?_,p.center,p.left.trans (pair_comm _ _),p.right.trans (pair_comm _ _),p.high,p.low⟩
  exact ⟨p.ab,p.ac,p.ae,p.ad,p.bc,p.be,p.bd,p.ce,p.cd,p.de.symm⟩

theorem Box.shared (p : D.Box i a b c d e) (h : D.HasBox j e) : j ∉ D.S b c := by
  intro hc
  have hne : i ≠ j := fun r => p.miss (r.symm ▸ hc)
  have he := p.gram hne
  have hzero : j ∉ D.S a a := by
    obtain ⟨x,y,hxy,hx,hy,hx',hy'⟩ := h.other p.ae.symm
    rw [← D.bind,D.two hx' hy' hxy]
    simp [hx.symm,hy.symm]
  rw [z_zero hzero,z_zero (show j ∉ D.S b e from fun g => h.miss p.be.symm (D.change_side g)),
    z_zero (show j ∉ D.S c e from fun g => h.miss p.ce.symm (D.change_side g))] at he
  rcases D.one_more p.toPent h hc with ⟨hb,hk⟩|⟨hb,hk⟩
  · rw [z_zero hk] at he
    exact z_ne p.BD hb (by linear_combination he / 2)
  rw [z_zero hk] at he
  exact z_ne p.CD hb (by linear_combination he / 2)

theorem Box.only (p : D.Box i a b c d e) {x : V} (h : D.HasBox j x)
    (hc : j ∈ D.S b c) : x=a := by
  rcases p.all x with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (h.miss p.bc hc).elim
  · exact (h.miss p.bc.symm (D.change_side hc)).elim
  · exact (p.reverse.shared h hc).elim
  exact (p.shared h hc).elim

end Family

end Five

end SparseWH
