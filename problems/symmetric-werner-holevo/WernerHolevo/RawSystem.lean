import WernerHolevo.Quadratic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! Each complex coordinate has two real addresses. Terms in the machine-readable
    system carry an explicit sign. -/
namespace Small

open Quad

structure Atom where
  re : ℕ
  im : ℕ

abbrev rprod (u v : Atom) : Poly :=
  [⟨false,u.re,v.re⟩,⟨true,u.im,v.im⟩]

abbrev iprod (u v : Atom) : Poly :=
  [⟨false,u.re,v.im⟩,⟨false,u.im,v.re⟩]

abbrev rdot (u v : Atom) : Poly :=
  [⟨false,u.re,v.re⟩,⟨false,u.im,v.im⟩]

abbrev idot (u v : Atom) : Poly :=
  [⟨false,u.im,v.re⟩,⟨true,u.re,v.im⟩]

def productEq (u v w : Atom) : List Poly :=
  [rprod u v ++ [⟨true,w.re,0⟩], iprod u v ++ [⟨true,w.im,0⟩]]

/-- Order 2r+1 has r+1 anti-diagonal coordinates up to reflection. -/
abbrev n (r : ℕ) := 2*r+1
abbrev m (r : ℕ) := r+1

def K (r i j : ℕ) : Atom :=
  let offset := 2+n r*i
  if j = 0 then ⟨offset,1⟩ else ⟨offset+(2*j-1),offset+2*j⟩

def H (r i j : ℕ) : Atom :=
  if i = r ∧ j ≠ 0 then
    let offset := 2+n r*m r+2*(j-1)
    ⟨offset,offset+1⟩
  else K r i j

def G (r j : ℕ) : Atom :=
  if j = 0 then ⟨0,1⟩ else
    let offset := 2+n r*m r+2*r+2*(j-1)
    ⟨offset,offset+1⟩

def digit (r j : ℕ) : ℕ :=
  let k := j % n r
  min k (n r-k)

def seq {A : Type} (l : ℕ) (f : ℕ → List A) : List A := (List.range l).flatMap f

def roots (r : ℕ) := seq (2*r) fun j =>
  productEq (G r (j+1)) (G r 1) (G r ((j+2)%n r))

def twists (r : ℕ) := seq r fun d =>
  productEq (K r r (d+1)) (G r ((d+1)*(d+1)%n r)) (H r r (d+1))

def corr (r i d : ℕ) := seq (n r) fun x =>
  rdot (K r i (digit r (x+d))) (K r i (digit r x))

def auto (r : ℕ) := seq (m r) fun i => seq r fun d => [corr r i (d+1)]

def diag (r d : ℕ) :=
  let f := seq (m r) fun i => rdot (H r i d) (H r i d)
  (if d=0 then f else f++f) ++ [⟨true,0,0⟩]

def norm (r : ℕ) := seq (m r) fun d => [diag r d]

def cross (r d e : ℕ) (f : Atom → Atom → Poly) :=
  seq (m r) fun i => f (H r i d) (H r i e)

def orth (r : ℕ) := seq (m r) fun d => seq (m r) fun e =>
  if d < e then [cross r d e rdot,cross r d e idot] else []

def equations (r : ℕ) : List Poly := roots r ++ twists r ++ auto r ++ norm r ++ orth r

def system (r : ℕ) := (equations r).get

def Solved (r : ℕ) := ExistsSolution (system r)

end Small

end WernerHolevo
