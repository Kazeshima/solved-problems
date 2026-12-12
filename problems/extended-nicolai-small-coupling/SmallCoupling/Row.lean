import SmallCoupling.Segment
import SmallCoupling.Signed

/-! Character on the periodic CAR row in the presence of arbitrary spectator multiplicity. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton Fracton.Segment

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] {n : ℕ} {z : ℂ}

def Witness (q u : End ℂ V) (z : ℂ) (n : ℕ) :=
  ∃ (G : End ℂ V) (m : ℕ), 1 ≤ m ∧ InDisk G ∧ Homog G G q z ∧ Homog G G u (-1) ∧
    homTrace q G = (m:ℂ) * Data.close z (Data.state z n)

theorem weighted_periodic (S : Segment V n) (e : S.q = 0)
    (m : Mode V) (h : S.Free m) (hz : ‖z‖ = 1) :
    Witness (S.word + m.c * S.first * S.last) (total S) z n := by
  let D := display (trim h)
  let b := m.split.trans (D.e.prodCongr D.e)
  let f := twin z (grading D.r z n)
  let G := b.symm.conj f
  have t : D.r = 0 := display_zero _ (trimmed_zero h e)
  have cq : Intertwines b (S.word + m.c * S.first * S.last) (Path.line D.r n).close :=
    assemble_close (Path.line D.r n) D.e m.split_c
      (trimmed h) D.q (trimmed_first h) D.a (trimmed_last h) D.b
  have cu : Intertwines b (total S) (liftOdd (vertexSum D.r n)) :=
    (trimmed_total h).trans (displayed (trim h)).lift
  have ig : Intertwines b G f := by
    intro x
    change b (b.symm (f (b.symm.symm x))) = _
    rw [b.apply_symm_apply,b.symm_symm]
  have c := colored t z n
  have w : Homog f f (Path.line D.r n).close z := weighted_cone c.q c.ends
  have a : z ≠ 0 := fun p => by simp [p] at hz
  exact ⟨G,finrank ℂ D.W,display_positive S e m h,
    transfer_disk ig ((grading_disk _ hz _).twin hz), transfer_weight ig cq w,
    transfer_weight ig cu (total_weight _ _ _),
    (transfer_trace ig cq w a).trans (signed_closed t a n)⟩

theorem weighted_row (c d : Fin (n+1) → Mode V)
    (cc : Pairwise (fun i j => (c i).Separate (c j)))
    (dd : Pairwise (fun i j => (d i).Separate (d j)))
    (cd : ∀ i j, (c i).Separate (d j)) (hz : ‖z‖ = 1) :
    Witness (row (fun i => (c i).c) (fun i => (d i).c)) (∑ i, (c i).c) z n := by
  let S : Segment V n := {
    q := 0
    c := c
    d := fun i => d i.castSucc
    nil := fun _ => rfl
    cc := cc
    dd := fun _ _ h => dd (fun H => h (Fin.castSucc_injective _ H))
    cd := fun _ _ => cd _ _
    cq := fun _ => Mode.Avoids.zero _
    dq := fun _ => Mode.Avoids.zero _ }
  have h : S.Free (d (Fin.last n)) :=
    ⟨Mode.Avoids.zero _,fun _ => (cd _ _).symm,fun i => dd (Fin.castSucc_ne_last i).symm⟩
  have v := weighted_periodic S rfl _ h hz
  rw [word,show S.q = 0 from rfl,zero_add] at v
  exact v

end SmallCoupling.Graded
