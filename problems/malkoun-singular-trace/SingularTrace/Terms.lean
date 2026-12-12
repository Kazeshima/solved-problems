import SingularTrace.Powers

/-! # Real trace words and their symmetries -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace

/-- Shifts from -2 through 2, encoded by adding two. -/
abbrev Shift := Fin 5

def val (s : Shift) : ℤ := (s.val : ℤ) - 2
def opp (s : Shift) : Shift := ⟨4-s.val, by omega⟩
def pick (n : ℕ) : Shift := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

theorem val_opp (s : Shift) : val (opp s) = -val s := by
  simp only [val, opp]
  omega

/-- A trace of three letters, each followed by a power of W. -/
structure Term where
  a : Letter
  b : Letter
  c : Letter
  r : Shift
  s : Shift
  t : Shift
  deriving DecidableEq, Repr

namespace Term

def turn (w : Term) : Term := ⟨w.b,w.c,w.a,w.s,w.t,w.r⟩
def adj (w : Term) : Term := ⟨w.c,w.b,w.a,opp w.s,opp w.r,opp w.t⟩
def rename (w : Term) (f : Letter → Letter) : Term :=
  ⟨f w.a,f w.b,f w.c,w.r,w.s,w.t⟩

def reflect (w : Term) (hint : ℕ) : Term :=
  if hint % 2 = 0 then w else w.adj

def rotate (v : Term) (hint : ℕ) : Term :=
  match (hint / 2) % 3 with
    | 0 => v
    | 1 => v.turn
    | _ => v.turn.turn

def cycle (v : Term) (hint : ℕ) : Term :=
  match (hint / 6) % 3 with
    | 0 => v
    | 1 => v.rename Word.cyc
    | _ => (v.rename Word.cyc).rename Word.cyc

def flip (v : Term) (hint : ℕ) : Term :=
  if (hint / 18) % 2 = 0 then v else v.rename Word.swap

def move (w : Term) (hint : ℕ) : Term :=
  (((w.reflect hint).rotate hint).cycle hint).flip hint

def pack (s : Shift) (n : ℕ) := s.val + 5*n
def code (w : Term) :=
  Word.push w.a (Word.push w.b (Word.push w.c (pack w.r (pack w.s w.t.val))))
def decode (n : ℕ) : Term :=
  let k := n / 6 / 6 / 6
  ⟨digit n, digit (n / 6), digit (n / 6 / 6), pick k, pick (k / 5), pick (k / 5 / 5)⟩

theorem decode_code (w : Term) : decode w.code = w := by
  have hd (i : Letter) (n : ℕ) : digit (Word.push i n) = i := by
    apply Fin.ext
    simp [digit, Word.push, Nat.mod_eq_of_lt i.isLt]
  have hq (i : Letter) (n : ℕ) : Word.push i n / 6 = n := by
    unfold Word.push
    omega
  have hp (i : Shift) (n : ℕ) : pick (pack i n) = i := by
    apply Fin.ext
    simp [pick, pack, Nat.mod_eq_of_lt i.isLt]
  have hr (i : Shift) (n : ℕ) : pack i n / 5 = n := by
    unfold pack
    omega
  have hz (i : Shift) : pick i.val = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simp only [decode, code, hd, hq, hp, hr, hz]

end Term

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (W : Uni ι) (u : Six ι) (w : Term) : ℝ :=
  tr ((u.get w.a * pw W (val w.r)) * ((u.get w.b * pw W (val w.s)) *
    (u.get w.c * pw W (val w.t))))

def sym (W : Uni ι) (u : Six ι) (w : Term) := Six.orbit (fun v => value W v w) u

variable (W : Uni ι)

theorem value_turn (u : Six ι) (w : Term) : value W u w.turn = value W u w := by
  unfold value Term.turn
  rw [tr_rot (u.get w.a * pw W (val w.r))]
  simp only [mul_assoc]

theorem value_adj {u : Six ι} (hu : u.Herm) (w : Term) : value W u w.adj = value W u w := by
  unfold value Term.adj
  conv_rhs => rw [← tr_star]
  simp only [val_opp, pw_neg, conjTranspose_mul, (hu _).eq, mul_assoc]
  rw [tr_rot (pw W (val w.t))ᴴ]
  simp only [mul_assoc]

theorem sym_turn (u : Six ι) (w : Term) : sym W u w.turn = sym W u w := by
  simp only [sym, value_turn]

theorem sym_adj {u : Six ι} (hu : u.Herm) (w : Term) : sym W u w.adj = sym W u w := by
  simp only [sym, Six.orbit]
  rw [value_adj W hu, value_adj W hu.next, value_adj W hu.next.next, value_adj W hu.flip,
    value_adj W hu.flip.next, value_adj W hu.flip.next.next]

theorem sym_next (u : Six ι) (w : Term) : sym W u (w.rename Word.cyc) = sym W u w := by
  unfold sym
  have h (v : Six ι) : value W v (w.rename Word.cyc) = value W v.next w := by
    simp only [value, Term.rename, Six.get_next]
  simp only [h]
  exact Six.orbit_next (fun v => value W v w) u

theorem sym_flip (u : Six ι) (w : Term) : sym W u (w.rename Word.swap) = sym W u w := by
  unfold sym
  have h (v : Six ι) : value W v (w.rename Word.swap) = value W v.flip w := by
    simp only [value, Term.rename, Six.get_flip]
  simp only [h]
  exact Six.orbit_flip (fun v => value W v w) u

theorem sym_move {u : Six ι} (hu : u.Herm) (w : Term) (hint : ℕ) :
    sym W u (Term.decode (w.move hint).code) = sym W u w := by
  have hf (w : Term) : sym W u (w.flip hint) = sym W u w := by
    unfold Term.flip
    split <;> first | rfl | apply sym_flip
  have hc (w : Term) : sym W u (w.cycle hint) = sym W u w := by
    unfold Term.cycle
    split <;> simp only [sym_next]
  have hr (w : Term) : sym W u (w.rotate hint) = sym W u w := by
    unfold Term.rotate
    split <;> simp only [sym_turn]
  rw [Term.decode_code, Term.move, hf, hc, hr]
  unfold Term.reflect
  split
  · rfl
  · exact sym_adj W hu w

end
end SingularTrace
