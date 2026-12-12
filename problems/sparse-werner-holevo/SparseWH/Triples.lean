import SparseWH.TripleArithmetic

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

variable {k : Idx}

structure Triple (D : Family) (a b c d e : V) (i j k : Idx) : Prop
    extends Pent a b c d e where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  members : D.S b c = {i,j,k}
  paired : D.S b c = D.S d e

/-- Multiply by the conjugate of the isolated entry. -/
def R (D : Family) (a : V) (i : Idx) (x y : V) := D.U i x y * conj (D.U i a a)

namespace Triple

variable (p : D.Triple a b c d e i j k) {u : Idx}

include p

theorem single (h : u ∈ D.S b c) : Complex.normSq (D.U u a a) = 1 := by
  have g : u ∈ D.S d e := p.paired ▸ h
  apply D.sole
  intro x hx
  rcases p.all x with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (p.ac ((D.all_match u) p.ab.symm p.bc (D.change_side hx) h)).elim
  · exact (p.ab ((D.all_match u) p.ac.symm p.bc.symm (D.change_side hx) (D.change_side h))).elim
  · exact (p.ae ((D.all_match u) p.ad.symm p.de (D.change_side hx) g)).elim
  exact (p.ad ((D.all_match u) p.ae.symm p.de.symm (D.change_side hx) (D.change_side g))).elim

theorem aa (h : u ∈ D.S b c) : D.R a u a a = 1 := by
  rw [R,Complex.mul_conj,p.single h,Complex.ofReal_one]

theorem prod (h : u ∈ D.S b c) (x y z w : V) :
    D.R a u x y * conj (D.R a u z w) = D.U u x y * conj (D.U u z w) := by
  simp only [R,map_mul,starRingEnd_self_apply]
  have he : D.U u a a * conj (D.U u a a)=1 := p.aa h
  linear_combination D.U u x y * conj (D.U u z w) * he

theorem live (h : u ∈ D.S b c) {x y : V} (hx : u ∈ D.S x y) : D.R a u x y ≠ 0 := by
  intro he
  have hz := p.prod h x y x y
  rw [he,zero_mul] at hz
  exact z_ne hx hx hz.symm

theorem left : i ∈ D.S b c := by rw [p.members];simp
theorem middle : j ∈ D.S b c := by rw [p.members];simp
theorem right : k ∈ D.S b c := by rw [p.members];simp

theorem sum3 (f : Idx → ℂ) : ∑ u ∈ D.S b c, f u = f i+f j+f k := by
  rw [p.members]
  simp [p.ij,p.ik,p.jk,add_assoc]

theorem cut {x y : V} (hx : D.S b c = D.S x y) (z w : V) :
    D.R a i x y * conj (D.R a i z w) + D.R a j x y * conj (D.R a j z w) +
      D.R a k x y * conj (D.R a k z w) = ∑ u, D.U u x y * conj (D.U u z w) := by
  rw [p.prod p.left,p.prod p.middle,p.prod p.right,
    ← p.sum3 (fun u => D.U u x y * conj (D.U u z w))]
  refine sum_subset (subset_univ _) ?_
  intro u _ hu
  rw [hx] at hu
  simp [D.zero hu]

end Triple

end Family

end Five

end SparseWH
