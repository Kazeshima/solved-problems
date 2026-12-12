import SmallCoupling.Grading
import Fracton.Resolution

/-! Reflection preserves the two variable weights. The explicit two-vertex and swap
maps are from Fracton.Reflection. Their private implementations are repeated here
to verify the extra commuting relation on each sector. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton Fracton.Path

namespace Mirror

private def swapTerms {V : Type} [AddCommGroup V] :
    PairSpace (PairSpace V) → PairSpace (PairSpace V)
  | ((a,b,c,d),(e,f,g,h),(i,j,k,l),(m,n,o,p)) =>
      ((-a,-e,i,m),(-b,-f,j,n),(c,g,k,o),(d,h,l,p))

set_option maxHeartbeats 600000 in
private def swap {V : Type} [AddCommGroup V] [Module ℂ V] :
    PairSpace (PairSpace V) ≃ₗ[ℂ] PairSpace (PairSpace V) where
  toFun := swapTerms
  invFun := swapTerms
  left_inv := by intro x; simp [swapTerms]
  right_inv := by intro x; simp [swapTerms]
  map_add' := by intro x y; simp only [swapTerms,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,neg_add]
  map_smul' := by intro c x; simp [swapTerms]

private theorem swap_eq {V : Type} [AddCommGroup V] [Module ℂ V] (x : PairSpace (PairSpace V)) :
    swap x = swapTerms x := rfl

private def interchange (P : Path) : Iso P.left.right P.right.left where
  e := swap
  q := by
    rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
    simp [Path.left,Path.right,Path.flip,swap_eq,swapTerms,neg_add,add_comm,add_assoc,add_left_comm]
  a := by
    rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
    simp [Path.left,Path.right,Path.flip,swap_eq,swapTerms]
  b := by
    rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
    simp [Path.left,Path.right,Path.flip,swap_eq,swapTerms]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- At two vertices, exchange their generators and negate the edge. -/
private def baseTerms : PairSpace (V × V) → PairSpace (V × V)
  | ((a,b),(c,d),(e,f),(g,h)) => ((-a,-g),(f,-d),(e,c),(-b,h))

private def base : PairSpace (V × V) ≃ₗ[ℂ] PairSpace (V × V) where
  toFun := baseTerms
  invFun := baseTerms
  left_inv := by intro x; simp [baseTerms]
  right_inv := by intro x; simp [baseTerms]
  map_add' := by intro x y; simp [baseTerms,neg_add,add_comm]
  map_smul' := by intro c x; simp [baseTerms]

private theorem base_eq (x : PairSpace (V × V)) : base x = baseTerms x := rfl

variable [FiniteDimensional ℂ V] (q : V →ₗ[ℂ] V)

private def two : Iso (start q).right (start q).left where
  e := base
  q := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [Path.left,Path.right,Path.flip,start,base_eq,baseTerms,neg_add,add_comm]
  a := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [Path.left,Path.right,Path.flip,start,base_eq,baseTerms,neg_add,add_comm]
  b := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [Path.left,Path.right,Path.flip,start,base_eq,baseTerms,neg_add,add_comm]

private def move : (n : ℕ) → Iso (line q n).right (line q n).left
  | 0 => two q
  | n+1 => (move n).right.trans (interchange (line q n))

def mirror : (n : ℕ) → Iso (line q n) (line q n).flip
  | 0 => ⟨LinearEquiv.refl _ _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | n+1 => (move q n).trans (mirror n).left


variable {P Q T : Path} {G : End ℂ P.V} {J : End ℂ Q.V} {K : End ℂ T.V}

def Respects (e : Iso P Q) (G : End ℂ P.V) (J : End ℂ Q.V) :=
  ∀ x, e.e (G x) = J (e.e x)

theorem Respects.trans {e : Iso P Q} {f : Iso Q T}
    (a : Respects e G J) (b : Respects f J K) : Respects (e.trans f) G K := by
  intro x
  exact (congrArg f.e (a x)).trans (b _)

theorem Respects.flip {e : Iso P Q} (a : Respects e G J) :
    Respects e.flip G J := a

theorem Respects.right {e : Iso P Q} {z : ℂ} (a : Respects e G J) :
    Respects e.right (along z G) (along z J) := by
  rintro ⟨x,y,u,w⟩
  simp [Iso.right,Path.right,along,twin,triple,a _]

theorem Respects.left {e : Iso P Q} {z : ℂ} (a : Respects e G J) :
    Respects e.left (along z G) (along z J) := a.flip.right.flip

set_option maxHeartbeats 600000 in
private theorem swap_preserves (z : ℂ) (G : End ℂ P.V) :
    Respects (interchange P) (along z (along z G)) (along z (along z G)) := by
  rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
  simp [Path.left,Path.right,Path.flip,interchange,swap_eq,swapTerms,along,twin,triple]

private theorem move_preserves (z : ℂ) (n : ℕ) :
    Respects (move q n) (along z (grading q z n)) (along z (grading q z n)) := by
  induction n with
  | zero =>
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [Path.line,Path.left,Path.right,Path.flip,Path.start,move,two,base_eq,baseTerms,grading,along,twin,triple]
  | succ n ih => exact ih.right.trans (swap_preserves z _)

theorem preserves (z : ℂ) (n : ℕ) :
    Respects (mirror q n) (grading q z n) (grading q z n) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => exact (move_preserves q z n).trans ih.left

end Mirror
end SmallCoupling.Graded
