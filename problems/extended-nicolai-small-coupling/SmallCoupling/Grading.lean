import SmallCoupling.Endpoint
import Fracton.Path
import Fracton.Mode

/-! The edge grading and the total vertex operator on recursively split paths. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V : Type} [AddCommGroup V] [Module ℂ V] {z : ℂ}

def along (z : ℂ) (G : End ℂ V) : End ℂ (PairSpace V) :=
  triple z G (twin (-z) G)

structure Colored (P : Path) (G : End ℂ P.V) (z : ℂ) : Prop where
  q : Homog G G P.q z
  a : Homog G G P.a (-1)
  b : Homog G G P.b (-1)

theorem weighted_extend {G a : End ℂ V} (ha : Homog G G a (-1)) :
    Homog (along z G) (along z G) (extendA a) (-1) := by
  rintro ⟨x,y,u,w⟩
  simp [along,triple,twin,ha _]

theorem weighted_new (G : End ℂ V) :
    Homog (along z G) (along z G) extendB (-1) := by
  rintro ⟨x,y,u,w⟩
  simp [along,triple,twin]

theorem Colored.right {P : Path} {G : End ℂ P.V} (h : Colored P G z) :
    Colored P.right (along z G) z := by
  refine ⟨?_, weighted_extend h.a, weighted_new G⟩
  rintro ⟨x,y,u,w⟩
  simp [Path.right,along,triple,twin,h.q _,h.b _,smul_add,add_comm]

theorem Colored.ends {P : Path} {G : End ℂ P.V} (h : Colored P G z) :
    Homog G G (P.a.comp P.b) 1 := by
  intro x
  simp [h.a _,h.b _]

theorem InDisk.twin {G : End ℂ V} (d : InDisk G) (h : ‖z‖ = 1) :
    InDisk (Graded.twin z G) := d.prod (d.smul h)

theorem InDisk.along {G : End ℂ V} (d : InDisk G) (h : ‖z‖ = 1) :
    InDisk (Graded.along z G) :=
  (d.smul h).prod (d.neg.prod (d.twin (by rw [norm_neg,h])))

theorem Homog.add {G a b : End ℂ V} (ha : Homog G G a z) (hb : Homog G G b z) :
    Homog G G (a+b) z := by intro x; rw [add_apply,map_add,ha,hb,add_apply,smul_add]

variable [FiniteDimensional ℂ V]

def grading (q : End ℂ V) (z : ℂ) : (n : ℕ) → End ℂ (Path.line q n).V
  | 0 => twin (-1) LinearMap.id
  | n+1 => along z (grading q z n)

def vertexSum (q : End ℂ V) : (n : ℕ) → End ℂ (Path.line q n).V
  | 0 => create
  | n+1 => extendA (vertexSum q n) + extendB

theorem colored {q : End ℂ V} (hq : q = 0) (z : ℂ) (n : ℕ) :
    Colored (Path.line q n) (grading q z n) z := by
  induction n with
  | zero =>
    subst q
    constructor <;> rintro ⟨x,y⟩ <;> simp [Path.line,Path.start,grading,twin]
  | succ n ih => exact ih.right

theorem grading_disk (q : End ℂ V) (h : ‖z‖ = 1) (n : ℕ) :
    InDisk (grading q z n) := by
  induction n with
  | zero => exact (InDisk.id V).twin (by simp)
  | succ n ih => exact ih.along h

theorem vertex_weight (q : End ℂ V) (z : ℂ) (n : ℕ) :
    Homog (grading q z n) (grading q z n) (vertexSum q n) (-1) := by
  induction n with
  | zero =>
    change Homog (twin (-1) (LinearMap.id : End ℂ V)) (twin (-1) LinearMap.id) create (-1)
    rintro ⟨x,y⟩
    simp [twin]
  | succ n ih => exact (weighted_extend ih).add (weighted_new _)

theorem total_weight (q : End ℂ V) (z : ℂ) (n : ℕ) :
    Homog (twin z (grading q z n)) (twin z (grading q z n)) (liftOdd (vertexSum q n)) (-1) := by
  rintro ⟨x,y⟩
  simp [twin,vertex_weight q z n _]

end SmallCoupling.Graded
