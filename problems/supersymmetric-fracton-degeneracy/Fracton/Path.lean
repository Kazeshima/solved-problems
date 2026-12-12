import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The recursive chain itself, before taking homology.

Order sectors by the occurrences of the two new modes e, y as e, y, 1, e∧y.
If b is the old terminal generator, the new summand of the differential
is left multiplication by e∧y∧b. The left endpoint changes sign on the
two singleton sectors. The right endpoint is left multiplication by y.
-/

noncomputable section
namespace Fracton
open Module LinearMap

abbrev PairSpace (V : Type) := V × V × V × V

def extendQ {V : Type} [AddCommGroup V] [Module ℂ V] (q b : V →ₗ[ℂ] V) :
    PairSpace V →ₗ[ℂ] PairSpace V :=
  (-q).prodMap ((-q).prodMap ((q.comp (LinearMap.fst ℂ V V)).prod
    (b.comp (LinearMap.fst ℂ V V) + q.comp (LinearMap.snd ℂ V V))))

def extendA {V : Type} [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] V) :
    PairSpace V →ₗ[ℂ] PairSpace V :=
  (-a).prodMap ((-a).prodMap (a.prodMap a))

def extendB {V : Type} [AddCommGroup V] [Module ℂ V] : PairSpace V →ₗ[ℂ] PairSpace V :=
  let t := LinearMap.snd ℂ V (V × V × V)
  let u := (LinearMap.snd ℂ V (V × V)).comp t
  (0 : PairSpace V →ₗ[ℂ] V).prod (((LinearMap.fst ℂ V V).comp u).prod
    ((0 : PairSpace V →ₗ[ℂ] V).prod (-LinearMap.fst ℂ V (V × V × V))))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

@[simp] theorem extendQ_apply (q b : V →ₗ[ℂ] V) (x y z w : V) :
    extendQ q b (x,y,z,w) = (-q x,-q y,q z,b z + q w) := rfl

@[simp] theorem extendA_apply (a : V →ₗ[ℂ] V) (x y z w : V) :
    extendA a (x,y,z,w) = (-a x,-a y,a z,a w) := rfl

@[simp] theorem extendB_apply (x y z w : V) :
    extendB (x,y,z,w) = (0,z,0,-x) := rfl

structure Path where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  q : V →ₗ[ℂ] V
  a : V →ₗ[ℂ] V
  b : V →ₗ[ℂ] V

attribute [instance] Path.add Path.mod Path.finite

namespace Path

variable [FiniteDimensional ℂ V]

def start (q : V →ₗ[ℂ] V) : Path where
  V := V × V
  q := q.prodMap (-q)
  a := (LinearMap.inr ℂ V V).comp (LinearMap.fst ℂ V V)
  b := (LinearMap.inr ℂ V V).comp (LinearMap.fst ℂ V V)

def flip (P : Path) : Path where
  V := P.V
  q := P.q
  a := P.b
  b := P.a

def right (P : Path) : Path where
  V := PairSpace P.V
  q := extendQ P.q P.b
  a := extendA P.a
  b := extendB

def left (P : Path) : Path := P.flip.right.flip

def line (q : V →ₗ[ℂ] V) : ℕ → Path
  | 0 => start q
  | n+1 => (line q n).right

/-- Adding the closing edge with the ordered pair of endpoint generators.
The sign of this single edge can be changed by negating its generator. -/
def close (P : Path) : (P.V × P.V) →ₗ[ℂ] (P.V × P.V) :=
  (P.q.comp (LinearMap.fst ℂ P.V P.V)).prod
    ((P.a.comp P.b).comp (LinearMap.fst ℂ P.V P.V) -
      P.q.comp (LinearMap.snd ℂ P.V P.V))

structure Valid (P : Path) : Prop where
  nil : ∀ x, P.q (P.q x) = 0
  aa : ∀ x, P.a (P.a x) = 0
  bb : ∀ x, P.b (P.b x) = 0
  ab : ∀ x, P.a (P.b x) = -P.b (P.a x)
  aq : ∀ x, P.a (P.q x) = -P.q (P.a x)
  bq : ∀ x, P.b (P.q x) = -P.q (P.b x)

variable {P : Path}

theorem Valid.a_cycles (h : P.Valid) (x : P.V) (hx : P.q x = 0) : P.q (P.a x) = 0 := by
  simpa [hx] using (h.aq x).symm

theorem Valid.b_cycles (h : P.Valid) (x : P.V) (hx : P.q x = 0) : P.q (P.b x) = 0 := by
  simpa [hx] using (h.bq x).symm

theorem Valid.step (h : P.Valid) : P.right.Valid := by
  constructor <;> rintro ⟨x,y,z,w⟩ <;>
    simp [right,h.nil,h.aa,h.bb,h.ab,h.aq,h.bq,neg_add,add_comm]

theorem valid {q : V →ₗ[ℂ] V} (hq : ∀ x, q (q x) = 0) (n : ℕ) : (line q n).Valid := by
  induction n with
  | zero =>
    constructor <;> rintro ⟨x,y⟩ <;> simp [line,start,hq]
  | succ n ih => exact ih.step

theorem Valid.closed (h : P.Valid) (z : P.V × P.V) : P.close (P.close z) = 0 := by
  obtain ⟨x,y⟩ := z
  simp [close,h.nil,h.aq,h.bq]

end Path
end Fracton
