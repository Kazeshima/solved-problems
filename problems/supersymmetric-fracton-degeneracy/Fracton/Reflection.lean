import Fracton.Path

/-!
The endpoint ranks agree by reflection. Construct reflection at every length
by moving the latest pair of modes past the pairs already present. The sign
is negative exactly when both pairs are in a singleton sector.
-/

noncomputable section
namespace Fracton.Path

structure Iso (P Q : Path) where
  e : P.V ≃ₗ[ℂ] Q.V
  q : ∀ x, e (P.q x) = Q.q (e x)
  a : ∀ x, e (P.a x) = Q.a (e x)
  b : ∀ x, e (P.b x) = Q.b (e x)

variable {P Q T : Path}

def Iso.trans (f : Iso P Q) (g : Iso Q T) : Iso P T where
  e := f.e.trans g.e
  q := fun x => by simp [f.q,g.q]
  a := fun x => by simp [f.a,g.a]
  b := fun x => by simp [f.b,g.b]

def Iso.flip (f : Iso P Q) : Iso P.flip Q.flip := ⟨f.e,f.q,f.b,f.a⟩

def Iso.right (f : Iso P Q) : Iso P.right Q.right where
  e := f.e.prodCongr (f.e.prodCongr (f.e.prodCongr f.e))
  q := by rintro ⟨x,y,z,w⟩; simp [Path.right,f.q,f.b]
  a := by rintro ⟨x,y,z,w⟩; simp [Path.right,f.a]
  b := by rintro ⟨x,y,z,w⟩; simp [Path.right]

def Iso.left (f : Iso P Q) : Iso P.left Q.left := f.flip.right.flip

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
    simp [left,right,flip,swap_eq,swapTerms,neg_add,add_comm,add_assoc,add_left_comm]
  a := by
    rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
    simp [left,right,flip,swap_eq,swapTerms]
  b := by
    rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩⟩
    simp [left,right,flip,swap_eq,swapTerms]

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
    simp [left,right,flip,start,base_eq,baseTerms,neg_add,add_comm]
  a := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [left,right,flip,start,base_eq,baseTerms,neg_add,add_comm]
  b := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩
    simp [left,right,flip,start,base_eq,baseTerms,neg_add,add_comm]

private def move : (n : ℕ) → Iso (line q n).right (line q n).left
  | 0 => two q
  | n+1 => (move n).right.trans (interchange (line q n))

def reflection : (n : ℕ) → Iso (line q n) (line q n).flip
  | 0 => ⟨LinearEquiv.refl _ _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | n+1 => (move q n).trans (reflection n).left

end Fracton.Path
