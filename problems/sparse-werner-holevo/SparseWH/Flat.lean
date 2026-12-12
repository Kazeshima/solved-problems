import SparseWH.Triples

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable {D : Family} {a b c d e : V} {i j : Idx}

namespace Triple

variable {k : Idx} (p : D.Triple a b c d e i j k) {u : Idx}

include p

theorem ortho {x y : V} (hx : D.S b c = D.S x y) (hxy : x≠y) (z : V) :
    D.R a i x y * conj (D.R a i z z) + D.R a j x y * conj (D.R a j z z) +
      D.R a k x y * conj (D.R a k z z) = 0 := by
  rw [p.cut hx]
  apply D.cols
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact hxy rfl

theorem vanishes {x y : V} (hx : D.S b c = D.S x y) (hxy : x≠y) :
    D.R a i x y + D.R a j x y + D.R a k x y = 0 := by
  simpa only [p.aa p.left,p.aa p.middle,p.aa p.right,map_one,mul_one] using p.ortho hx hxy a

theorem inner :
    D.R a i b c * conj (D.R a i d e) + D.R a j b c * conj (D.R a j d e) +
      D.R a k b c * conj (D.R a k d e) = 0 := by
  rw [p.cut rfl]
  exact D.cols _ _ _ _ (by simp [Same,p.bd,p.be])

theorem norm :
    2 * (D.R a i b c * conj (D.R a i b c) + D.R a j b c * conj (D.R a j b c) +
      D.R a k b c * conj (D.R a k b c)) = 5 := by
  rw [p.cut rfl]
  simp_rw [Complex.mul_conj,← Complex.ofReal_sum]
  exact_mod_cast D.norm b c p.bc

theorem flat (x : V) : D.R a i x x = D.R a j x x ∧ D.R a j x x = D.R a k x x :=
  Three.flat (p.vanishes rfl p.bc) (p.vanishes p.paired p.de)
    p.inner p.norm (p.live p.left (p.paired ▸ p.left : i ∈ D.S d e))
    (p.ortho rfl p.bc x) (p.ortho p.paired p.de x)

end Triple

end Family

end Five

end SparseWH
