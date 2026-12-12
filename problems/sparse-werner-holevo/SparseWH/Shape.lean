import SparseWH.Columns

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable (D : Family) {a b c d e : V} {i j : Idx}

def N (i : Idx) (x : V) := univ.filter (fun y => D.U i x y ≠ 0)

theorem flip (h : i ∈ D.S a b) : b ∈ D.N i a := by
  simpa only [S,N,mem_filter,mem_univ,true_and] using h

theorem flip' (h : b ∈ D.N i a) : i ∈ D.S a b := by
  simpa only [S,N,mem_filter,mem_univ,true_and] using h

theorem bind (x y : V) (i : Idx) : y ∈ D.N i x ↔ i ∈ D.S x y :=
  ⟨D.flip',D.flip⟩

theorem two (h : i ∈ D.S a b) (h' : i ∈ D.S a c) (hne : b ≠ c) :
    D.N i a = {b,c} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (D.flip h) (singleton_subset_iff.mpr (D.flip h'))
  rw [card_eq_two.mpr ⟨b,c,hne,rfl⟩]
  simpa only [width_card] using (D.thin i) a

theorem sole (h : ∀ x, i ∈ D.S a x → x=b) : Complex.normSq (D.U i a b) = 1 := by
  have he := (D.good i).gram a a
  rw [pick_yes rfl,sum_eq_single b] at he
  · rw [Complex.mul_conj] at he
    exact_mod_cast he
  · intro c _ hc
    simp [D.zero (mt (h c) hc)]
  simp

theorem intersect (hab : a ≠ b) (ha : i ∈ D.S a c) (hb : i ∈ D.S b c) :
    ∃ d, d ≠ c ∧ i ∈ D.S a d ∧ i ∈ D.S b d := by
  by_contra! h
  have he := (D.good i).gram a b
  rw [pick_no hab,sum_eq_single c] at he
  · exact mul_ne_zero ((D.mem _ _ _).mp ha) ((map_ne_zero _).mpr ((D.mem _ _ _).mp hb)) he
  · intro d _ hd
    by_cases hd' : i ∈ D.S a d
    · simp [D.zero (h d hd hd')]
    simp [D.zero hd']
  simp

def Matching (i : Idx) : Prop := ∀ {a b c : V}, a≠b → a≠c →
  i ∈ D.S a b → i ∈ D.S a c → b=c

/-- All five rows of the four-cycle support, with singleton a. -/
structure Box (i : Idx) (a b c d e : V) : Prop extends Pent a b c d e where
  center : D.N i a = {a}
  left : D.N i b = {d,e}
  right : D.N i c = {d,e}
  low : D.N i d = {b,c}
  high : D.N i e = {b,c}

theorem Box.exchange (h : D.Box i a b c d e) : D.Box i a d e b c := by
  refine ⟨?_,h.center,h.low,h.high,h.left,h.right⟩
  exact ⟨h.ad,h.ae,h.ab,h.ac,h.de,h.bd.symm,h.cd.symm,h.be.symm,h.ce.symm,h.bc⟩

def HasBox (i : Idx) (a : V) : Prop := ∃ b c d e, D.Box i a b c d e

end Family

end Five

end SparseWH
