import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The local problem after eliminating a degree-three site.

Write X_i = i σ_i. For the normalized difference Δ between two real-linear
functionals on these monomials, p.single is −Δ(X_i), p.pair is Δ(X_j X_k)
and z is Δ(X₁ X₂ X₃). The form below evaluates the comparison after adding
a rooted insertion at i. The two other indices enter symmetrically.
-/

namespace StarCover
noncomputable section

structure Port where
  single : ℝ
  pair : ℝ
  nn : 0 ≤ single

/-- An upper bound for the cubic and pair terms in a rooted insertion.
The five parameters are two pair coefficients, the cubic coefficient,
a common lower bound on both incoming linear terms, and the linear cost. -/
def Test (z : ℝ) (p q r : Port) (d h e n c : ℝ) : Prop :=
  h * p.pair + e * z + n * (q.single + r.single) ≤
    c * p.single + d * (q.pair + r.pair)

namespace Test
variable {z : ℝ} {p q r : Port} {d h e n c d' h' e' n' c' : ℝ}

theorem scale (a : Test z p q r d h e n c) {w : ℝ} (hw : 0 < w) :
    Test z p q r (w*d) (w*h) (w*e) (w*n) (w*c) := by
  unfold Test at *
  linarith only [mul_le_mul_of_nonneg_left a hw.le]

theorem add (a : Test z p q r d h e n c) (b : Test z p q r d' h' e' n' c') :
    Test z p q r (d+d') (h+h') (e+e') (n+n') (c+c') := by
  unfold Test at *
  linarith only [a,b]

theorem weaken (a : Test z p q r d h e n c) (hn : n' ≤ n) (hc : c ≤ c') :
    Test z p q r d h e n' c' := by
  unfold Test at *
  linarith only [a, mul_le_mul_of_nonneg_right hn (add_nonneg q.nn r.nn),
    mul_le_mul_of_nonneg_right hc p.nn]

end Test

def mix (u a b : ℝ) : ℝ := (1-u)*a + u*b

theorem mix_self (u a : ℝ) : mix u a a = a := by unfold mix; ring

theorem Test.mix {z : ℝ} {p q r : Port} {d h e n c d' h' e' n' c' u : ℝ}
    (a : Test z p q r d h e n c) (b : Test z p q r d' h' e' n' c')
    (hu : 0 ≤ u) (hv : u ≤ 1) :
    Test z p q r (StarCover.mix u d d') (StarCover.mix u h h')
      (StarCover.mix u e e') (StarCover.mix u n n') (StarCover.mix u c c') := by
  unfold Test StarCover.mix at *
  linarith only [mul_le_mul_of_nonneg_left b hu,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hv)]

/-- A packet records one linear inequality and the signs needed for balancing. -/
structure Packet (z : ℝ) (p q r : Port) (d h e n c : ℝ) : Prop where
  test : Test z p q r d h e n c
  positive : 0 < e
  incoming : 0 < n
  trade : d*h ≤ n*e

end
end StarCover
