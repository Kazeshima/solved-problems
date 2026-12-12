import Fracton.Operators
import Fracton.Path

/-! Arrange two successive unoccupied/occupied splittings in the four-sector order. -/

noncomputable section
namespace Fracton

variable {V W U X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]

def arrange : ((X × X) × X × X) ≃ₗ[ℂ] PairSpace X where
  toFun := fun z => (z.2.1,z.1.2,z.1.1,z.2.2)
  invFun := fun z => ((z.2.2.1,z.2.1),z.1,z.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem arrange_old (q : Op X) :
    Intertwines arrange (liftOdd (liftOdd q)) (extendA q) := by
  rintro ⟨⟨z,y⟩,x,w⟩
  change _ = extendA q (x,y,z,w)
  simp [arrange]

private theorem arrange_new :
    Intertwines arrange (liftOdd (create : Op (X × X))) extendB := by
  rintro ⟨⟨z,y⟩,x,w⟩
  simp [arrange]

def edgeOp : Op (PairSpace X) :=
  let v := LinearMap.snd ℂ X (X × X × X)
  let w := (LinearMap.snd ℂ X (X × X)).comp v
  ((LinearMap.fst ℂ X X).comp w).prod
    ((0 : PairSpace X →ₗ[ℂ] X).prod
      ((0 : PairSpace X →ₗ[ℂ] X).prod ((LinearMap.fst ℂ X (X × X)).comp v)))

private theorem arrange_edge :
    Intertwines arrange (create : Op ((X × X) × X × X)) edgeOp := by
  rintro ⟨⟨z,y⟩,x,w⟩
  rfl

private theorem combined_q (q b : Op X) :
    extendA q + edgeOp * extendB * extendA b = extendQ q b := by
  apply LinearMap.ext
  rintro ⟨x,y,z,w⟩
  simp [Module.End.mul_apply,edgeOp,add_comm]

variable {e : V ≃ₗ[ℂ] W × W} {f : W ≃ₗ[ℂ] U × U} {g : U ≃ₗ[ℂ] X}
  {q a b u v : Op V} {q₁ a₁ b₁ v₁ : Op W} {q₂ a₂ b₂ : Op U} {q₃ a₃ b₃ : Op X}

def assemble (e : V ≃ₗ[ℂ] W × W) (f : W ≃ₗ[ℂ] U × U) (g : U ≃ₗ[ℂ] X) :
    V ≃ₗ[ℂ] PairSpace X :=
  let k := f.trans (g.prodCongr g)
  (e.trans (k.prodCongr k)).trans arrange

theorem assemble_left (h : Intertwines e a (liftOdd a₁)) (k : Intertwines f a₁ (liftOdd a₂))
    (l : Intertwines g a₂ a₃) : Intertwines (assemble e f g) a (extendA a₃) :=
  (h.trans (k.trans l.lift).lift).trans (arrange_old _)

theorem assemble_right (g : U ≃ₗ[ℂ] X) (h : Intertwines e v (liftOdd v₁))
    (k : Intertwines f v₁ create) : Intertwines (assemble e f g) v extendB :=
  (h.trans (k.trans (Intertwines.create g)).lift).trans arrange_new

theorem assemble_word
    (hu : Intertwines e u create) (hv : Intertwines e v (liftOdd v₁))
    (hv' : Intertwines f v₁ create)
    (hq : Intertwines e q (liftOdd q₁)) (hq' : Intertwines f q₁ (liftOdd q₂))
    (hq'' : Intertwines g q₂ q₃)
    (hb : Intertwines e b (liftOdd b₁)) (hb' : Intertwines f b₁ (liftOdd b₂))
    (hb'' : Intertwines g b₂ b₃) :
    Intertwines (assemble e f g) (q + u * v * b) (extendQ q₃ b₃) := by
  have he : Intertwines (assemble e f g) u edgeOp :=
    (hu.trans (Intertwines.create (f.trans (g.prodCongr g)))).trans arrange_edge
  rw [← combined_q]
  exact (assemble_left hq hq' hq'').add
    ((he.mul (assemble_right g hv hv')).mul (assemble_left hb hb' hb''))

theorem assemble_close (T : Path) (p : W ≃ₗ[ℂ] T.V)
    (hu : Intertwines e u create)
    (hq : Intertwines e q (liftOdd q₁)) (hq' : Intertwines p q₁ T.q)
    (ha : Intertwines e a (liftOdd a₁)) (ha' : Intertwines p a₁ T.a)
    (hb : Intertwines e b (liftOdd b₁)) (hb' : Intertwines p b₁ T.b) :
    Intertwines (e.trans (p.prodCongr p)) (q + u * a * b) T.close := by
  have he : liftOdd T.q + create * liftOdd T.a * liftOdd T.b = T.close := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp [Module.End.mul_apply,Path.close,sub_eq_add_neg,add_comm]
  rw [← he]
  exact (hq.trans hq'.lift).add
    (((hu.trans (Intertwines.create p)).mul (ha.trans ha'.lift)).mul (hb.trans hb'.lift))

end Fracton
