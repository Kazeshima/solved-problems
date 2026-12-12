import Fracton.Operators
import Mathlib.Algebra.BigOperators.Fin

/-!
Physical row operators. With an edge eᵢ attached to the step i → i+1, the
summand is eᵢ cᵢ₊₁ cᵢ. The orientation changes only the global sign at g = 0.
-/

noncomputable section
namespace Fracton

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ}

def openSum (c : Fin (n+1) → Op V) (d : Fin n → Op V) : Op V :=
  ∑ i, d i * c i.succ * c i.castSucc

def row (c d : Fin (n+1) → Op V) : Op V :=
  openSum c (fun i => d i.castSucc) + d (Fin.last n) * c 0 * c (Fin.last n)

theorem openSum_succ (c : Fin (n+2) → Op V) (d : Fin (n+1) → Op V) :
    openSum c d = openSum (fun i => c i.castSucc) (fun i => d i.castSucc) +
      d (Fin.last n) * c (Fin.last (n+1)) * c (Fin.last n).castSucc := by
  unfold openSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc,Fin.succ_last]

theorem split_openSum {c : Fin (n+1) → Op V} {d : Fin n → Op V}
    {c' : Fin (n+1) → Op W} {d' : Fin n → Op W} (e : V ≃ₗ[ℂ] W × W)
    (hc : ∀ i, Intertwines e (c i) (liftOdd (c' i)))
    (hd : ∀ i, Intertwines e (d i) (liftOdd (d' i))) :
    Intertwines e (openSum c d) (liftOdd (openSum c' d')) := by
  unfold openSum
  rw [← liftOdd_sum]
  apply Intertwines.sum
  intro i _
  rw [← liftOdd_triple]
  exact ((hd i).mul (hc _)).mul (hc _)

theorem row_avoids {c d : Fin (n+1) → Op V} {m : Mode V}
    (hc : ∀ i, m.Avoids (c i)) (hd : ∀ i, m.Avoids (d i)) : m.Avoids (row c d) :=
  Mode.Avoids.add (Mode.Avoids.sum _ _ (fun i _ =>
    (hd i.castSucc).triple (hc i.succ) (hc i.castSucc))) ((hd _).triple (hc _) (hc _))

/-- A row of n+1 vertices, n internal edges and a disjoint background q. -/
structure Segment (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) where
  q : Op V
  c : Fin (n+1) → Mode V
  d : Fin n → Mode V
  nil : ∀ x, q (q x) = 0
  cc : Pairwise (fun i j => (c i).Separate (c j))
  dd : Pairwise (fun i j => (d i).Separate (d j))
  cd : ∀ i j, (c i).Separate (d j)
  cq : ∀ i, (c i).Avoids q
  dq : ∀ i, (d i).Avoids q

namespace Segment

def word (S : Segment V n) : Op V :=
  S.q + openSum (fun i => (S.c i).c) (fun i => (S.d i).c)

def first (S : Segment V n) : Op V := (S.c 0).c
def last (S : Segment V n) : Op V := (S.c (Fin.last n)).c

structure Free (S : Segment V n) (m : Mode V) : Prop where
  q : m.Avoids S.q
  c : ∀ i, m.Separate (S.c i)
  d : ∀ i, m.Separate (S.d i)

variable {S : Segment V n} {m p : Mode V}

def trim (a : S.Free m) : Segment m.Vac n where
  q := m.cut _ a.q
  c := fun i => Mode.descend (a.c i)
  d := fun i => Mode.descend (a.d i)
  nil := Mode.cut_nil S.nil a.q
  cc := fun _ _ h => (S.cc h).descend (a.c _) (a.c _)
  dd := fun _ _ h => (S.dd h).descend (a.d _) (a.d _)
  cd := fun i j => (S.cd i j).descend (a.c _) (a.d _)
  cq := fun i => (a.c i).avoids (S.cq _) a.q
  dq := fun i => (a.d i).avoids (S.dq _) a.q

theorem Free.trim (a : S.Free m) (b : S.Free p) (h : m.Separate p) :
    (Segment.trim a).Free (Mode.descend h) :=
  ⟨h.avoids b.q a.q,fun j => (b.c j).descend h (a.c j),
    fun j => (b.d j).descend h (a.d j)⟩

theorem trimmed (a : S.Free m) : Intertwines m.split S.word (liftOdd (trim a).word) := by
  unfold word
  rw [← liftOdd_add]
  exact (m.split_odd a.q).add (split_openSum m.split
    (fun i => m.split_odd (a.c i).c) (fun i => m.split_odd (a.d i).c))

theorem trimmed_first (a : S.Free m) :
    Intertwines m.split S.first (liftOdd (trim a).first) := m.split_odd (a.c 0).c

theorem trimmed_last (a : S.Free m) :
    Intertwines m.split S.last (liftOdd (trim a).last) := m.split_odd (a.c _).c

variable (R : Segment V (n+1))

def prev : Segment V n where
  q := R.q
  c := fun i => R.c i.castSucc
  d := fun i => R.d i.castSucc
  nil := R.nil
  cc := fun _ _ h => R.cc (fun H => h (Fin.castSucc_injective _ H))
  dd := fun _ _ h => R.dd (fun H => h (Fin.castSucc_injective _ H))
  cd := fun _ _ => R.cd _ _
  cq := fun _ => R.cq _
  dq := fun _ => R.dq _

def edge : Mode V := R.d (Fin.last n)
def vertex : Mode V := R.c (Fin.last (n+1))

theorem edge_free : R.prev.Free R.edge :=
  ⟨R.dq _,fun _ => (R.cd _ _).symm,fun i => R.dd (Fin.castSucc_ne_last i).symm⟩

theorem vertex_free : R.prev.Free R.vertex :=
  ⟨R.cq _,fun i => R.cc (Fin.castSucc_ne_last i).symm,fun _ => R.cd _ _⟩

theorem last_pair : R.edge.Separate R.vertex := (R.cd _ _).symm

theorem word_step : R.word = R.prev.word + R.edge.c * R.vertex.c * R.prev.last := by
  unfold word
  rw [openSum_succ,← add_assoc]
  rfl

end Segment
end Fracton
