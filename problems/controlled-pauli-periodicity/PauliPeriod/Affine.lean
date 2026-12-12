import PauliPeriod.Pairs
import Mathlib.Tactic.Abel

/-! Degree at most one or two, defined using differences. The codomain
need not be a binary module, for example phases take values in ℤ/4. -/

namespace PauliPeriod

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]

def inc (p : V → W) (v x : V) := p (x+v) - p x
def Aff (p : V → W) := ∀ v x y, inc p v x = inc p v y
def Quad (p : V → W) := ∀ v, Aff (inc p v)

variable {p q : V → W} {r : W → U}

theorem aff_const (c : W) : Aff (fun _ : V => c) := by
  intro v x y; rfl

theorem aff_additive (h : ∀ x y, p (x+y) = p x+p y) : Aff p := by
  intro v x y
  simp only [inc,h,add_sub_cancel_left]

theorem aff_id : Aff (fun x : V => x) := aff_additive (fun _ _ => rfl)

theorem Aff.step (h : Aff p) (x v : V) : p (x+v) = p x + inc p v 0 := by
  rw [← h v x 0, inc, add_sub_cancel]

theorem Aff.toQuad (h : Aff p) : Quad p := by
  intro v
  rw [show inc p v = fun _ => inc p v 0 from funext (fun x => h v x 0)]
  exact aff_const _

theorem Aff.add (h : Aff p) (e : Aff q) : Aff (fun x => p x + q x) := by
  intro v x y
  simp only [inc, h.step x v, h.step y v, e.step x v, e.step y v]
  abel

theorem Aff.comp (h : Aff r) (e : Aff p) : Aff (fun x => r (p x)) := by
  intro v x y
  simp only [inc, e.step x v, e.step y v]
  exact h _ _ _

theorem Aff.pair (h : Aff p) {s : V → U} (e : Aff s) :
    Aff (fun x => (p x,s x)) :=
  fun v x y => Prod.ext (h v x y) (e v x y)

theorem Aff.pre (h : Aff p) (e : Quad r) : Quad (fun x => r (p x)) := by
  intro v
  rw [show inc (fun x => r (p x)) v = fun x => inc r (inc p v 0) (p x) from by
    funext x; simp only [inc,h.step x v,zero_add]]
  exact (e _).comp h

theorem Quad.post (h : Quad p) (e : Aff r) : Quad (fun x => r (p x)) := by
  intro v
  rw [show inc (fun x => r (p x)) v = fun x => inc r (inc p v x) 0 from by
    funext x
    rw [← e _ (p x) 0]
    simp only [inc,add_sub_cancel]]
  have a : Aff (fun y => inc r y 0) := by
    intro w x y
    simp only [inc, zero_add, sub_sub_sub_cancel_right]
    exact e w x y
  exact a.comp (h _)

theorem Quad.add (h : Quad p) (e : Quad q) : Quad (fun x => p x + q x) := by
  intro v
  rw [show inc (fun x => p x + q x) v = fun x => inc p v x + inc q v x from by
    funext x; simp only [inc]; abel]
  exact (h v).add (e v)

theorem Quad.pair (h : Quad p) {s : V → U} (e : Quad s) :
    Quad (fun x => (p x,s x)) :=
  fun v => (h v).pair (e v)

theorem Aff.smul [Module Bit W] {c : V → Bit} (h : Aff c) (e : Aff p) :
    Quad (fun x => c x • p x) := by
  intro v
  let a := inc c v 0
  let b := inc p v 0
  have E : inc (fun x => c x • p x) v =
      (fun x => c x • b + a • (p x+b)) := by
    funext x
    change c (x+v) • p (x+v) - c x • p x = _
    rw [h.step, e.step, add_smul, smul_add (c x), add_assoc, add_sub_cancel_left]
  rw [E]
  exact ((aff_additive (p := fun z : Bit => z • b) (fun _ _ => add_smul _ _ _)).comp h).add
    ((aff_additive (p := fun z : W => a • z) (fun _ _ => smul_add _ _ _)).comp
      (e.add (aff_const b)))

theorem Quad.fn {ι : Type} {q : V → ι → W}
    (h : ∀ i, Quad (fun x => q x i)) : Quad q := by
  intro v u x y
  exact funext (fun i => h i v u x y)

end PauliPeriod
