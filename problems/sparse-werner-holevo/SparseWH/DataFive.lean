import SparseWH.Diagonal

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

abbrev V := Fin 5
abbrev Idx := Fin 15

structure Family where
  U : Idx → Operator 5
  good : ∀ i, Good (V := V) (U i)
  thin : ∀ i, Sparse 2 (U i)
  rows : ∀ i j, i ≠ j → hs (U i) (U j) = 0
  norm : ∀ a b, a ≠ b → 2 * ∑ i, Complex.normSq (U i a b) = 5
  cols : ∀ a b c d, ¬ Same a b c d → ∑ i, U i a b * conj (U i c d) = 0

theorem extract (h : Achieves 5 2) : Nonempty Family := by
  obtain ⟨U,hu,h⟩ := h
  have hc : Fintype.card (Fin (target 5)) = target 5 := Fintype.card_fin _
  refine ⟨⟨U,fun i => toGood (hu i).1 (hu i).2.1,fun i => (hu i).2.2,?_,?_,?_⟩⟩
  · intro i j hij
    exact hs_orthogonal h hc hij
  · intro a b hab
    simpa [hab] using cell_total h hc (fun i => (hu i).1) a b
  intro a b c d hd
  have he := (implements_iff _ _).mp h a b c d
  simp only [amplitude,mul_assoc,← mul_sum,pair_zero hd,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num [target])

structure Pent (a b c d e : V) : Prop where
  ab : a≠b
  ac : a≠c
  ad : a≠d
  ae : a≠e
  bc : b≠c
  bd : b≠d
  be : b≠e
  cd : c≠d
  ce : c≠e
  de : d≠e

variable {a b c d e : V}

theorem Pent.all (p : Pent a b c d e) (x : V) :
    x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by
  have h : ({a,b,c,d,e} : Finset V) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [V,p.ab,p.ac,p.ad,p.ae,p.bc,p.bd,p.be,p.cd,p.ce,p.de]
  have hx : x ∈ ({a,b,c,d,e} : Finset V) := h.symm ▸ mem_univ x
  simpa using hx

theorem Pent.sum {R : Type} [AddCommMonoid R] (p : Pent a b c d e) (f : V → R) :
    ∑ x, f x = f a + (f b + (f c + (f d + f e))) := by
  rw [show (univ : Finset V) = {a,b,c,d,e} from by
    ext x; simpa using p.all x]
  simp [p.ab,p.ac,p.ad,p.ae,p.bc,p.bd,p.be,p.cd,p.ce,p.de]

theorem complete {b c d e : V} (bc : b≠c) (bd : b≠d) (be : b≠e)
    (cd : c≠d) (ce : c≠e) (de : d≠e) : ∃ a, Pent a b c d e := by
  have h : ∃ a : V, a ∉ ({b,c,d,e} : Finset V) := by
    by_contra! h
    have := card_le_card (show univ ⊆ ({b,c,d,e} : Finset V) from fun i _ => h i)
    simp [V,bc,bd,be,cd,ce,de] at this
  obtain ⟨a,ha⟩ := h
  simp at ha
  exact ⟨a,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,bc,bd,be,cd,ce,de⟩

end Five

end SparseWH
