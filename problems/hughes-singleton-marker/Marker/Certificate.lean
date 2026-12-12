import Marker.Side
import Marker.Join
import Marker.Masked

/-!
# Certifying the degree for all possible marker positions

A lower bound from each side leaves three possible positions of the
inserted y in the displayed frame. The two outward charges cover
the middle position, and a guaranteed additional charge on one
side covers each of the other two positions.
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b s w : List α}
  {c i j p q d e f g h k : Nat}

theorem Expansion.add_clean (he : Expansion x a s p d) (hz : z ≠ x)
    (hs : s.getLast? ≠ some x) : Expansion x (a++[z]) (s++[z]) p d := by
  induction he with
  | last a p =>
    have hp : p = 0 := by
      cases p with
      | zero => rfl
      | succ p => exact False.elim (hs (by rw [← Nat.add_assoc,run_end]; simp))
    exact (Expansion.last a p).close hp.symm hz
  | @gap v w p d i j t ht he ih =>
    have hw : w.getLast? ≠ some x := by
      intro hw
      obtain ⟨r,rfl⟩ := List.getLast?_eq_some_iff.mp hw
      apply hs
      rw [← List.cons_append,← List.append_assoc,List.getLast?_concat]
    simpa using (ih hw).gap i j t ht

variable [DecidableEq α]

theorem certify (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : Side x z a s p d g) (hb : Side x t b w q e h)
    (hleft : Blocked x y c z a j i k) (hright : Blocked x y c t b i j f)
    (hg : 0 < g ∨ i ≠ c) (hh : 0 < h ∨ j ≠ c) (hmid : 0 < g+h)
    (hins : Insert (d+e+2) (run x (p+f)++[y]++run x (q+k))
      (frame x a z c t b) (patternWord x y s z i j t w)) :
    Attained (run x (p+f)++[y]++run x (q+k)) (frame x a z c t b) (d+e+2) := by
  refine ⟨_,exact_by_masks hins (by omega) (by omega) ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,r,u,v,d',e',hv,hw,hl,hr,hle⟩ := marked_lower hm₁ hm₂ hm₀
  have hv' : r++l.reverse = frame x b t c z a := by
    simpa using congrArg List.reverse hv.symm
  have hw' : v++y::u.reverse = patternWord x y w t j i z s := by
    simpa using congrArg List.reverse hw.symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.pay hz ht hy hv.symm hw.symm hl hright hg
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hb.pay ht hz hy hv' hw' hr hleft hh
  have hs : other x u + other x v = other x s + other x w + 2 := by
    have := congrArg (other x) hw
    simp [patternWord,flank,other_reverse,other,hz,ht,hy] at this
    omega
  omega

end Hughes.Gap
