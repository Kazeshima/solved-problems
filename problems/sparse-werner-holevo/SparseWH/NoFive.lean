import SparseWH.Flat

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

theorem gram (h : u ∈ D.S b c) (x y : V) :
    ∑ z, D.R a u x z * conj (D.R a u y z) = pick (x=y) := by
  simp_rw [p.prod h]
  exact (D.good u).gram x y

theorem row (h : u ∈ D.S b c) (x : V) :
    D.R a u x b * conj (D.R a u c b) + D.R a u x c * conj (D.R a u c c) = pick (x=c) := by
  have hm : D.Matching u := D.all_match u
  have hz (y : V) (hy : c ≠ y) (hy' : b ≠ y) : D.R a u c y = 0 := by
    simp [R,D.zero (D.no_double hm p.bc.symm (D.change_side h) hy hy')]
  have he := p.gram h x c
  rw [p.sum,hz _ p.ac.symm p.ab.symm,hz _ p.cd p.bd,hz _ p.ce p.be] at he
  simpa using he

theorem len (h : u ∈ D.S b c) :
    D.R a u b c * conj (D.R a u b c) + D.R a u c c * conj (D.R a u c c)=1 := by
  have hs : D.R a u c b = D.R a u b c := by rw [R,R,(D.good u).symm c b]
  simpa [hs] using p.row h c

theorem orth (h : u ∈ D.S b c) :
    D.R a u b b * conj (D.R a u b c) + D.R a u b c * conj (D.R a u c c)=0 := by
  have hs : D.R a u c b = D.R a u b c := by rw [R,R,(D.good u).symm c b]
  simpa [hs,p.bc] using p.row h b

theorem impossible : False := by
  have hb := p.flat b
  have hc := p.flat c
  apply Three.sign (u := D.R a i b b) (v := D.R a i c c)
    (a := D.R a i b c) (b := D.R a j b c) (c := D.R a k b c)
  · linear_combination p.norm / 2
  · exact p.len p.left
  · rw [hc.1]
    exact p.len p.middle
  · rw [hc.1,hc.2]
    exact p.len p.right
  · exact p.orth p.left
  · rw [hb.1,hc.1]
    exact p.orth p.middle
  · rw [hb.1,hb.2,hc.1,hc.2]
    exact p.orth p.right
  · exact p.vanishes rfl p.bc
  exact p.live p.left p.left

end Triple

theorem impossible (D : Family) : False := by
  obtain ⟨a,b,c,d,e,p,he,hc⟩ := D.triple
  obtain ⟨i,j,k,hij,hik,hjk,hm⟩ := card_eq_three.mp hc
  exact Triple.impossible (show D.Triple a b c d e i j k from ⟨p,hij,hik,hjk,hm,he⟩)

end Family

theorem no_two (h : Achieves 5 2) : False := by
  obtain ⟨D⟩ := extract h
  exact D.impossible

end Five

end SparseWH
