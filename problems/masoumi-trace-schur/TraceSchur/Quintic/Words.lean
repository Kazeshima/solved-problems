import TraceSchur.Basic
import Mathlib.Tactic.FinCases

/-! # Symmetries of a five-letter trace

A word uses three original matrices and their three auxiliary matrices.
Labels 0,1,2 stand for a,b,c and labels 3,4,5 stand for x,y,z.
A hint only chooses a symmetry operation. A wrong hint can prevent cancellation,
but cannot identify words with distinct symmetrised real traces.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Quintic

abbrev Letter := Fin 6
def digit (i : ℕ) : Letter := ⟨i % 6, Nat.mod_lt _ (by decide)⟩

structure Word where
  a : Letter
  b : Letter
  c : Letter
  d : Letter
  e : Letter
  deriving DecidableEq, Repr

namespace Word

def turn (w : Word) : Word := ⟨w.b,w.c,w.d,w.e,w.a⟩
def rev (w : Word) : Word := ⟨w.e,w.d,w.c,w.b,w.a⟩
def rename (w : Word) (f : Letter → Letter) : Word :=
  ⟨f w.a,f w.b,f w.c,f w.d,f w.e⟩

def cyc : Letter → Letter := ![1,2,0,4,5,3]
def swap : Letter → Letter := ![0,2,1,3,5,4]

def move (w : Word) (hint : ℕ) : Word :=
  let v := if hint % 2 = 0 then w else w.rev
  let v := match (hint / 2) % 5 with
    | 0 => v
    | 1 => v.turn
    | 2 => v.turn.turn
    | 3 => v.turn.turn.turn
    | _ => v.turn.turn.turn.turn
  let v := match (hint / 10) % 3 with
    | 0 => v
    | 1 => v.rename cyc
    | _ => (v.rename cyc).rename cyc
  if (hint / 30) % 2 = 0 then v else v.rename swap

def push (i : Letter) (n : ℕ) := i.val + 6 * n
def code (w : Word) := push w.a (push w.b (push w.c (push w.d w.e.val)))
def decode (n : ℕ) : Word :=
  ⟨digit n, digit (n / 6), digit (n / 6 / 6), digit (n / 6 / 6 / 6),
    digit (n / 6 / 6 / 6 / 6)⟩

theorem decode_code (w : Word) : decode w.code = w := by
  have hd (i : Letter) (n : ℕ) : digit (push i n) = i := by
    apply Fin.ext
    simp [digit, push, Nat.mod_eq_of_lt i.isLt]
  have hq (i : Letter) (n : ℕ) : push i n / 6 = n := by
    unfold push
    omega
  have hz (i : Letter) : digit i.val = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simp only [decode, code, hd, hq, hz]

end Word

structure Six (ι : Type*) where
  a : Mat ι
  b : Mat ι
  c : Mat ι
  x : Mat ι
  y : Mat ι
  z : Mat ι

namespace Six

variable {ι : Type*}

def next (u : Six ι) : Six ι := ⟨u.b,u.c,u.a,u.y,u.z,u.x⟩
def flip (u : Six ι) : Six ι := ⟨u.a,u.c,u.b,u.x,u.z,u.y⟩
def get (u : Six ι) : Letter → Mat ι := ![u.a,u.b,u.c,u.x,u.y,u.z]

def Herm (u : Six ι) := ∀ i, (u.get i).IsHermitian

theorem get_next (u : Six ι) (i : Letter) : u.get (Word.cyc i) = u.next.get i := by
  fin_cases i <;> rfl
theorem get_flip (u : Six ι) (i : Letter) : u.get (Word.swap i) = u.flip.get i := by
  fin_cases i <;> rfl

theorem Herm.next {u : Six ι} (h : u.Herm) : u.next.Herm :=
  fun i => (u.get_next i) ▸ h (Word.cyc i)
theorem Herm.flip {u : Six ι} (h : u.Herm) : u.flip.Herm :=
  fun i => (u.get_flip i) ▸ h (Word.swap i)

noncomputable section

def orbit (F : Six ι → ℝ) (u : Six ι) : ℝ :=
  F u + F u.next + F u.next.next + F u.flip + F u.flip.next + F u.flip.next.next

theorem orbit_next (F : Six ι → ℝ) (u : Six ι) :
    orbit (fun v => F v.next) u = orbit F u := by
  unfold orbit
  change F u.next + F u.next.next + F u + F u.flip.next + F u.flip.next.next + F u.flip = _
  ring

theorem orbit_flip (F : Six ι → ℝ) (u : Six ι) :
    orbit (fun v => F v.flip) u = orbit F u := by
  unfold orbit
  change F u.flip + F u.flip.next.next + F u.flip.next + F u + F u.next.next + F u.next = _
  ring

variable [Fintype ι]

def value (u : Six ι) (w : Word) : ℝ :=
  tr (u.get w.a * (u.get w.b * (u.get w.c * (u.get w.d * u.get w.e))))

def sym (u : Six ι) (w : Word) := orbit (fun v => v.value w) u

theorem value_turn (u : Six ι) (w : Word) : u.value w.turn = u.value w := by
  unfold value Word.turn
  rw [tr_rot (u.get w.a)]
  simp only [mul_assoc]

theorem value_rev {u : Six ι} (hu : u.Herm) (w : Word) : u.value w.rev = u.value w := by
  unfold value Word.rev
  conv_rhs => rw [← tr_star]
  simp only [conjTranspose_mul, (hu _).eq, mul_assoc]

theorem sym_turn (u : Six ι) (w : Word) : u.sym w.turn = u.sym w := by
  simp only [sym, value_turn]

theorem sym_rev {u : Six ι} (hu : u.Herm) (w : Word) : u.sym w.rev = u.sym w := by
  simp only [sym, orbit]
  rw [value_rev hu, value_rev hu.next, value_rev hu.next.next, value_rev hu.flip,
    value_rev hu.flip.next, value_rev hu.flip.next.next]

theorem sym_next (u : Six ι) (w : Word) :
    u.sym (w.rename Word.cyc) = u.sym w := by
  unfold sym
  have h (v : Six ι) : v.value (w.rename Word.cyc) = v.next.value w := by
    simp only [value, Word.rename, get_next]
  simp only [h]
  exact orbit_next (fun v => v.value w) u

theorem sym_flip (u : Six ι) (w : Word) :
    u.sym (w.rename Word.swap) = u.sym w := by
  unfold sym
  have h (v : Six ι) : v.value (w.rename Word.swap) = v.flip.value w := by
    simp only [value, Word.rename, get_flip]
  simp only [h]
  exact orbit_flip (fun v => v.value w) u

theorem sym_move {u : Six ι} (hu : u.Herm) (w : Word) (hint : ℕ) :
    u.sym (Word.decode (w.move hint).code) = u.sym w := by
  rw [Word.decode_code]
  unfold Word.move
  dsimp only
  split <;> (try rw [sym_flip]) <;>
    split <;> (try simp only [sym_next]) <;>
    split <;> (try simp only [sym_turn]) <;>
    split <;> first | rfl | apply sym_rev hu

end
end Six
end TraceSchur.Quintic
