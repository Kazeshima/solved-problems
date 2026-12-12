import Fracton.Cone

/-!
CAR mode splitting. Conjugation of the vector space preserves the rank of the
differential. No inner product is used in this reduction.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V

variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

def Intertwines (e : V ≃ₗ[ℂ] W) (x : Op V) (y : Op W) : Prop :=
  ∀ v, e (x v) = y (e v)

theorem Intertwines.trans {e : V ≃ₗ[ℂ] W} {f : W ≃ₗ[ℂ] U}
    {x : Op V} {y : Op W} {z : Op U} (h : Intertwines e x y) (k : Intertwines f y z) :
    Intertwines (e.trans f) x z := by intro v; simp [h v,k (e v)]

theorem Intertwines.add {e : V ≃ₗ[ℂ] W} {x x' : Op V} {y y' : Op W}
    (h : Intertwines e x y) (k : Intertwines e x' y') : Intertwines e (x+x') (y+y') := by
  intro v
  simp [h v,k v]

theorem Intertwines.mul {e : V ≃ₗ[ℂ] W} {x x' : Op V} {y y' : Op W}
    (h : Intertwines e x y) (k : Intertwines e x' y') : Intertwines e (x*x') (y*y') := by
  intro v
  change e (x (x' v)) = y (y' (e v))
  rw [h,k]

theorem Intertwines.count_eq {e : V ≃ₗ[ℂ] W} {x : Op V} {y : Op W}
    (h : Intertwines e x y) : count x = count y := by
  have he : (range x).map e.toLinearMap = range y := by
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨e u,(h u).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := e.surjective u
      exact ⟨x v,⟨v,rfl⟩,h v⟩
  have hd := dim_map_inj (range x) e.toLinearMap e.injective
  rw [he] at hd
  have hs : size V = size W := congrArg Nat.cast e.finrank_eq
  unfold count rk
  rw [hs,hd]

/-- Pointwise anticommutation. -/
def Anti (a b : Op V) : Prop := ∀ x, a (b x) = -b (a x)

theorem Anti.symm {a b : Op V} (h : Anti a b) : Anti b a := by
  intro x
  rw [h,neg_neg]

structure Mode (V : Type) [AddCommGroup V] [Module ℂ V] where
  c : Op V
  d : Op V
  cc : ∀ x, c (c x) = 0
  dd : ∀ x, d (d x) = 0
  dc : ∀ x, d (c x) + c (d x) = x

def liftOdd (q : Op V) : Op (V × V) := q.prodMap (-q)

def create : Op (V × V) := (LinearMap.inr ℂ V V).comp (LinearMap.fst ℂ V V)

@[simp] theorem liftOdd_apply (q : Op V) (x y : V) : liftOdd q (x,y) = (q x,-q y) := rfl
@[simp] theorem create_apply (x y : V) : create (x,y) = (0,x) := rfl

namespace Mode
variable (m : Mode V)

abbrev Vac := ↥(ker m.d)

def projection : V →ₗ[ℂ] m.Vac :=
  m.d.codRestrict (ker m.d) (fun x => m.dd x)

@[simp] theorem projection_apply (x : V) : (m.projection x : V) = m.d x := rfl

theorem dc_vac (x : m.Vac) : m.d (m.c x) = x := by
  have h := m.dc x
  rw [show m.d x = 0 from x.property,map_zero,add_zero] at h
  exact h

def split : V ≃ₗ[ℂ] m.Vac × m.Vac where
  toFun := fun x => (m.projection (m.c x),m.projection x)
  invFun := fun y => y.1 + m.c y.2
  left_inv := m.dc
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · apply Subtype.ext
      change m.d (m.c ((x:V) + m.c y)) = x
      rw [map_add,m.cc,add_zero,m.dc_vac]
    · apply Subtype.ext
      change m.d ((x:V) + m.c y) = y
      rw [map_add,show m.d x = 0 from x.property,zero_add,m.dc_vac]
  map_add' := by intro x y; simp
  map_smul' := by intro c x; simp

@[simp] theorem split_symm (x y : m.Vac) : m.split.symm (x,y) = (x:V) + m.c y := rfl

theorem split_c : Intertwines m.split m.c create := by
  intro v
  change (m.projection (m.c (m.c v)),m.projection (m.c v)) = (0,m.projection (m.c v))
  rw [m.cc,map_zero]

structure Avoids (q : Op V) : Prop where
  c : Anti q m.c
  d : Anti q m.d

/-- Restrict an odd operator avoiding the mode to the unoccupied sector. -/
def cut (q : Op V) (hq : m.Avoids q) : Op m.Vac :=
  q.restrict (p := ker m.d) (fun x hx => by
    rw [mem_ker,hq.d.symm x,mem_ker.mp hx,map_zero,neg_zero])

@[simp] theorem cut_apply {q : Op V} (hq : m.Avoids q) (x : m.Vac) :
    (m.cut q hq x : V) = q x := rfl

theorem split_odd {q : Op V} (hq : m.Avoids q) :
    Intertwines m.split q (liftOdd (m.cut q hq)) := by
  intro v
  apply Prod.ext
  · apply Subtype.ext
    change m.d (m.c (q v)) = q (m.d (m.c v))
    rw [hq.c.symm v,map_neg,hq.d.symm,neg_neg]
  · apply Subtype.ext
    change m.d (q v) = -q (m.d v)
    exact hq.d.symm v

theorem size_split [FiniteDimensional ℂ V] : size V = 2*size m.Vac := by
  have h : size V = size (m.Vac × m.Vac) := congrArg Nat.cast m.split.finrank_eq
  rw [h,size_prod]
  ring

theorem count_split [FiniteDimensional ℂ V] {q : Op V} (hq : m.Avoids q) :
    count q = 2*count (m.cut q hq) := by
  have h : liftOdd (m.cut q hq) = cone (m.cut q hq) 0 := by
    ext x <;> simp [liftOdd,cone]
  rw [(m.split_odd hq).count_eq,h,spectator]

/-- The extra summands contain the chosen creation operator.
If the operator with those summands omitted avoids this mode, the count cannot decrease. -/
theorem prune [FiniteDimensional ℂ V] {q r : Op V} (hq : m.Avoids q)
    (h₁ : ∀ x, m.c (r x) = 0) (h₂ : ∀ x, r (m.c x) = 0) :
    count (q+r) ≤ count q := by
  let t := m.projection.comp (r.comp (ker m.d).subtype)
  have he : Intertwines m.split (q+r) (cone (m.cut q hq) t) := by
    intro x
    rw [add_apply,map_add,m.split_odd hq x]
    have hx : r (m.d (m.c x)) = r x := by
      have h := congrArg r (m.dc x)
      rwa [map_add,h₂,add_zero] at h
    change (_ + (m.projection (m.c (r x)),m.projection (r x))) = _
    rw [h₁,map_zero]
    have ht : t (m.projection (m.c x)) = m.projection (r x) := congrArg m.projection hx
    change liftOdd _ (m.projection (m.c x),m.projection x) + _ =
      cone _ _ (m.projection (m.c x),m.projection x)
    simp [ht,sub_eq_add_neg,add_comm]
  rw [he.count_eq,m.count_split hq]
  exact delete_mode _ _

end Mode
end Fracton
