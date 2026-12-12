import Cycle.Degree

/-!
# Arbitrary offsets and lengths in a single cycle

The period may be one. No relation between the two offsets is required.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

structure Wheel (α : Type) where
  period : Nat
  pos : 0 < period
  letter : Nat → α
  distinct : ∀ i j, i < period → j < period → letter i = letter j → i = j

def Wheel.word (c : Wheel α) (phase n : Nat) : List α :=
  initial (fun i => c.letter ((phase+i) % c.period)) n

def Wheel.source (c : Wheel α) (s t : Nat) : Streams α :=
  fun b i => c.letter (((if b then s else t)+i) % c.period)

theorem mod_next (d : Nat) (hd : 0 < d) (i : Nat) :
    (i+1) % d = if i % d + 1 = d then 0 else i % d + 1 := by
  have hi := Nat.mod_lt i hd
  rw [←Nat.mod_add_mod i d 1]
  split
  · rename_i h
    rw [h,Nat.mod_self]
  exact Nat.mod_eq_of_lt (by omega)

theorem mod_cancel (d : Nat) (hd : 0 < d) (i j : Nat) :
    (i+1)%d = (j+1)%d ↔ i%d = j%d := by
  rw [mod_next d hd i,mod_next d hd j]
  split <;> split <;> omega

theorem Wheel.equal (c : Wheel α) (i j : Nat) :
    c.letter (i%c.period) = c.letter (j%c.period) ↔ i%c.period = j%c.period :=
  ⟨c.distinct _ _ (Nat.mod_lt _ c.pos) (Nat.mod_lt _ c.pos),congrArg _⟩

theorem Wheel.coherent (c : Wheel α) (s t : Nat) : Coherent (c.source s t) := by
  intro a b i j
  unfold source
  rw [c.equal,c.equal,←Nat.add_assoc,←Nat.add_assoc]
  exact mod_cancel _ c.pos _ _

theorem Wheel.reads (c : Wheel α) (s t i j : Nat) :
    From (c.source s t) (c.word s i) (c.word t j) := by
  simp only [From,word,initial_length]
  exact ⟨rfl,rfl⟩

theorem Wheel.exchange (c : Wheel α) (s t i j : Nat) :
    Exchange (c.word s i) (c.word t j) :=
  (c.reads s t i j).exchange (c.coherent s t)

theorem Wheel.descend (c : Wheel α) (s t i j : Nat) (l r : Bool) :
    HasStep l r (c.word s i) (c.word t j) :=
  (c.reads s t i j).descend (c.coherent s t) l r

theorem Wheel.interval (c : Wheel α) (s t i j : Nat)
    (ha : Attained (c.word s i) (c.word t j) n) :
    ∀ k, 0 < k → k ≤ n → Attained (c.word s i) (c.word t j) k :=
  (c.descend s t i j false false).interval ha

end Hughes.Cycle
