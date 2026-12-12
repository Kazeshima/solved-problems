import Fracton.OpenChain
import Fracton.Row
import Fracton.Arrange

/-! From abstract CAR pairs to an ordinary periodic row, with arbitrary background. -/

noncomputable section
namespace Fracton
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}

namespace Segment

structure Display (S : Segment V n) where
  W : Type
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  [finite : FiniteDimensional ℂ W]
  r : Op W
  nil : ∀ x, r (r x) = 0
  e : V ≃ₗ[ℂ] (Path.line r n).V
  q : Intertwines e S.word (Path.line r n).q
  a : Intertwines e S.first (Path.line r n).a
  b : Intertwines e S.last (Path.line r n).b
  background : count S.q = 2 * 4^n * count r

attribute [instance] Display.add Display.mod Display.finite

def one (S : Segment V 0) : S.Display where
  W := (S.c 0).Vac
  r := (S.c 0).cut S.q (S.cq 0)
  nil := Mode.cut_nil S.nil (S.cq 0)
  e := (S.c 0).split
  q := by
    have h : S.word = S.q := by simp [word,openSum]
    rw [h]
    exact (S.c 0).split_odd (S.cq 0)
  a := (S.c 0).split_c
  b := (S.c 0).split_c
  background := by simpa using (S.c 0).count_split (S.cq 0)

def shorten (R : Segment V (n+1)) :
    Segment (Mode.descend R.last_pair).Vac n :=
  trim (R.edge_free.trim R.vertex_free R.last_pair)

def extend (R : Segment V (n+1)) (D : R.shorten.Display) : R.Display := by
  let h := R.edge_free
  let k := h.trim R.vertex_free R.last_pair
  let y := Mode.descend R.last_pair
  refine {
    W := D.W
    r := D.r
    nil := D.nil
    e := assemble R.edge.split y.split D.e
    q := ?_
    a := assemble_left (trimmed_first h) (trimmed_first k) D.a
    b := assemble_right D.e (R.edge.split_odd R.last_pair.c) y.split_c
    background := ?_ }
  · rw [word_step]
    exact assemble_word R.edge.split_c (R.edge.split_odd R.last_pair.c) y.split_c
      (trimmed h) (trimmed k) D.q (trimmed_last h) (trimmed_last k) D.b
  · have he : count R.q = 2 * count (trim h).q := R.edge.count_split h.q
    have hy : count (trim h).q = 2 * count R.shorten.q := y.count_split k.q
    rw [he,hy,D.background,pow_succ]
    ring

def display : {n : ℕ} → {V : Type} → [_a : AddCommGroup V] → [_b : Module ℂ V] →
    [_f : FiniteDimensional ℂ V] → (S : Segment V n) → S.Display
  | 0, _, _, _, _, S => one S
  | _+1, _, _, _, _, S => S.extend (display S.shorten)

theorem close (S : Segment V n) (m : Mode V) (h : S.Free m) :
    let t := S.word + m.c * S.first * S.last
    (∀ x, t (t x) = 0) ∧ (count t : ℝ) * 4^(n+1) = count S.q * periodic (n+1) := by
  let D := display (trim h)
  have he := assemble_close (Path.line D.r n) D.e m.split_c
    (trimmed h) D.q (trimmed_first h) D.a (trimmed_last h) D.b
  refine ⟨he.nil (Path.valid D.nil n).closed, ?_⟩
  have hb : count S.q = 2 * count (trim h).q := m.count_split h.q
  rw [he.count_eq, closed_count D.nil,hb,D.background,pow_succ]
  push_cast
  ring

end Segment

theorem row_count {q : Op V} (hq : ∀ x, q (q x) = 0)
    (c d : Fin (n+1) → Mode V)
    (cc : Pairwise (fun i j => (c i).Separate (c j)))
    (dd : Pairwise (fun i j => (d i).Separate (d j)))
    (cd : ∀ i j, (c i).Separate (d j))
    (cq : ∀ i, (c i).Avoids q) (dq : ∀ i, (d i).Avoids q) :
    let t := q + row (fun i => (c i).c) (fun i => (d i).c)
    (∀ x, t (t x) = 0) ∧ (count t : ℝ) * 4^(n+1) = count q * periodic (n+1) := by
  let S : Segment V n := {
    q := q
    c := c
    d := fun i => d i.castSucc
    nil := hq
    cc := cc
    dd := fun _ _ h => dd (fun H => h (Fin.castSucc_injective _ H))
    cd := fun _ _ => cd _ _
    cq := cq
    dq := fun _ => dq _ }
  have h : S.Free (d (Fin.last n)) :=
    ⟨dq _,fun _ => (cd _ _).symm,fun i => dd (Fin.castSucc_ne_last i).symm⟩
  dsimp only [row]
  rw [← add_assoc]
  exact S.close _ h

end Fracton
