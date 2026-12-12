import Fracton.Mode

/-! Anticommuting operators and restriction of an independent family of CAR pairs. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {I : Type} {x y z a b : Op V}

theorem Anti.add (hx : Anti x a) (hy : Anti y a) : Anti (x+y) a := by
  intro v
  simp [hx v,hy v,neg_add,add_comm]

theorem Anti.sub (hx : Anti x a) (hy : Anti y a) : Anti (x-y) a := by
  intro v
  simp [hx v,hy v,sub_eq_add_neg,add_comm]

theorem Anti.smul (hx : Anti x a) (t : ℂ) : Anti (t • x) a := by
  intro v
  simp [hx v]

theorem Anti.zero (a : Op V) : Anti 0 a := by intro v; simp

theorem Anti.sum (s : Finset I) (f : I → Op V) (h : ∀ i ∈ s, Anti (f i) a) :
    Anti (∑ i ∈ s, f i) a := by
  intro v
  simp only [LinearMap.sum_apply,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi v)

theorem Anti.triple (hx : Anti x a) (hy : Anti y a) (hz : Anti z a) : Anti (x*y*z) a := by
  intro v
  change x (y (z (a v))) = -a (x (y (z v)))
  rw [hz,map_neg,hy,map_neg,map_neg,hx,neg_neg]

theorem Anti.self (h : ∀ v, x (x v) = 0) : Anti x x := by intro v; simp [h]

theorem Intertwines.sum {e : V ≃ₗ[ℂ] W} (s : Finset I) (f : I → Op V) (g : I → Op W)
    (h : ∀ i ∈ s, Intertwines e (f i) (g i)) :
    Intertwines e (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro v
  simp only [LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi v)

theorem Intertwines.nil {e : V ≃ₗ[ℂ] W} {q : Op V} {r : Op W}
    (h : Intertwines e q r) (hr : ∀ v, r (r v) = 0) : ∀ v, q (q v) = 0 := by
  intro v
  apply e.injective
  rw [h,h,hr,map_zero]

theorem Intertwines.lift {e : V ≃ₗ[ℂ] W} {q : Op V} {r : Op W} (h : Intertwines e q r) :
    Intertwines (e.prodCongr e) (liftOdd q) (liftOdd r) := by
  rintro ⟨x,y⟩
  simp [h x,h y]

theorem Intertwines.create (e : V ≃ₗ[ℂ] W) :
    Intertwines (e.prodCongr e) Fracton.create Fracton.create := by
  rintro ⟨x,y⟩
  simp

theorem liftOdd_add (x y : Op V) : liftOdd x + liftOdd y = liftOdd (x+y) := by
  apply LinearMap.ext
  rintro ⟨v,w⟩
  simp [neg_add,add_comm]

theorem liftOdd_sum (s : Finset I) (f : I → Op V) :
    (∑ i ∈ s, liftOdd (f i)) = liftOdd (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp [liftOdd]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,liftOdd_add]

theorem liftOdd_triple (x y z : Op V) : liftOdd x * liftOdd y * liftOdd z = liftOdd (x*y*z) := by
  apply LinearMap.ext
  rintro ⟨v,w⟩
  change liftOdd x (liftOdd y (liftOdd z _)) = _
  simp [Module.End.mul_apply]

namespace Mode
variable {m p s : Mode V}

structure Separate (m p : Mode V) : Prop where
  c : m.Avoids p.c
  d : m.Avoids p.d

theorem Separate.symm (h : m.Separate p) : p.Separate m :=
  ⟨⟨h.c.c.symm,h.d.c.symm⟩,⟨h.c.d.symm,h.d.d.symm⟩⟩

theorem Avoids.zero (m : Mode V) : m.Avoids 0 := ⟨Anti.zero _,Anti.zero _⟩

theorem Avoids.add (hx : m.Avoids x) (hy : m.Avoids y) : m.Avoids (x+y) :=
  ⟨hx.c.add hy.c,hx.d.add hy.d⟩

theorem Avoids.triple (hx : m.Avoids x) (hy : m.Avoids y) (hz : m.Avoids z) :
    m.Avoids (x*y*z) := ⟨hx.c.triple hy.c hz.c,hx.d.triple hy.d hz.d⟩

theorem Avoids.sum (s : Finset I) (f : I → Op V) (h : ∀ i ∈ s, m.Avoids (f i)) :
    m.Avoids (∑ i ∈ s, f i) :=
  ⟨Anti.sum _ _ (fun i hi => (h i hi).c), Anti.sum _ _ (fun i hi => (h i hi).d)⟩

def descend (h : m.Separate p) : Mode m.Vac where
  c := m.cut _ h.c
  d := m.cut _ h.d
  cc := fun v => Subtype.ext (p.cc v)
  dd := fun v => Subtype.ext (p.dd v)
  dc := fun v => Subtype.ext (p.dc v)

theorem cut_anti (h : Anti x y) (hx : m.Avoids x) (hy : m.Avoids y) :
    Anti (m.cut _ hx) (m.cut _ hy) := fun v => Subtype.ext (h v)

theorem cut_nil (h : ∀ v, x (x v) = 0) (hx : m.Avoids x) :
    ∀ v, m.cut _ hx (m.cut _ hx v) = 0 := fun v => Subtype.ext (h v)

theorem Separate.avoids (h : m.Separate p) (a : p.Avoids x) (hx : m.Avoids x) :
    (descend h).Avoids (m.cut _ hx) := ⟨cut_anti a.c hx h.c,cut_anti a.d hx h.d⟩

theorem Separate.descend (h : p.Separate s) (hp : m.Separate p) (hs : m.Separate s) :
    (Mode.descend hp).Separate (Mode.descend hs) :=
  ⟨hp.avoids h.c hs.c,hp.avoids h.d hs.d⟩

end Mode
end Fracton
