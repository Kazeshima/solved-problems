import Cycle.Descent

/-!
# Equality of outputs as a constraint on turns

A letter uniquely determines the next letter in each stream, and the same
successor rule applies across the two streams. A cut is free precisely when
both current heads coincide.
-/

namespace Hughes.Cycle



abbrev Streams (α : Type) := Bool → Nat → α

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e : Bool}

def Coherent (g : Streams α) : Prop :=
  ∀ a b i j, g a (i+1) = g b (j+1) ↔ g a i = g b j

def headAt (g : Streams α) (h : Path) (i : Nat) (b : Bool) := g b (mass h b i)

def free (g : Streams α) (h : Path) (i : Nat) : Prop :=
  headAt g h i true = headAt g h i false

def emit (g : Streams α) (h : Path) (i : Nat) : α := headAt g h i (h (i+1))

def SameOutput (n : Nat) (g : Streams α) (h p : Path) : Prop :=
  ∀ i, i < n → emit g h i = emit g p i

def Coupled (g : Streams α) (h p : Path) (i : Nat) : Prop :=
  headAt g h i (h i) = headAt g p i (p i) ∧
  headAt g h i (!h i) = headAt g p i (!p i)

theorem free_iff (g : Streams α) (h : Path) (i : Nat) (a : Bool) :
    free g h i ↔ headAt g h i a = headAt g h i (!a) := by
  cases a <;> simp [free, eq_comm]

theorem Coupled.tie (hc : Coupled g h p i) : free g h i ↔ free g p i := by
  rw [free_iff _ _ _ (h i),hc.1,hc.2]
  exact (free_iff _ _ _ (p i)).symm

theorem Coupled.at_zero (g : Streams α) (he : h 0 = p 0) : Coupled g h p 0 := by
  simp [Coupled,headAt,he,mass]

theorem Coupled.head (hc : Coupled g h p i) (a b : Bool) :
    headAt g h i a = headAt g p i b ↔ free g h i ∨ (h i != a) = (p i != b) := by
  rw [free_iff g h i (h i),hc.1,hc.2]
  by_cases ha : a = h i
  · subst a
    rw [hc.1]
    by_cases hb : b = p i
    · subst b; simp
    rw [same_or_not hb]
    cases p i <;> simp
  rw [same_or_not ha,hc.2]
  by_cases hb : b = p i
  · subst b
    cases h i <;> simp [eq_comm]
  rw [same_or_not hb]
  cases p i <;> cases h i <;> simp

theorem Coupled.turn (hc : Coupled g h p i) :
    emit g h i = emit g p i ↔ free g h i ∨ step h i = step p i :=
  hc.head _ _

theorem Coupled.next (hc : Coupled g h p i) (hg : Coherent g)
    (he : emit g h i = emit g p i) : Coupled g h p (i+1) := by
  have hn : headAt g h i (!h (i+1)) = headAt g p i (!p (i+1)) := by
    apply (hc.head _ _).mpr
    rcases hc.turn.mp he with hz | ht
    · exact Or.inl hz
    right
    unfold step at ht
    simpa using ht
  constructor
  · simp only [headAt,mass,beq_self_eq_true,bit_true]
    exact (hg _ _ _ _).mpr he
  · have aux (b : Bool) : (b == (!b)) = false := by cases b <;> rfl
    simp only [headAt,mass,aux,bit_false,Nat.add_zero]
    exact hn

theorem Fits.coupled (hf : Fits n (free g h) h p) (hg : Coherent g) (hi : i ≤ n) :
    Coupled g h p i := by
  induction i with
  | zero => exact Coupled.at_zero g hf.ends.1
  | succ i ih =>
    have hc := ih (by omega)
    apply hc.next hg
    apply hc.turn.mpr
    by_cases he : free g h i
    · exact Or.inl he
    exact Or.inr (hf.fixed i (by omega) he)

theorem Fits.output (hf : Fits n (free g h) h p) (hg : Coherent g) : SameOutput n g h p := by
  intro i hi
  apply (hf.coupled hg (Nat.le_of_lt hi)).turn.mpr
  by_cases he : free g h i
  · exact Or.inl he
  exact Or.inr (hf.fixed i (by omega) he)

theorem SameOutput.coupled (he : SameOutput n g h p) (hg : Coherent g)
    (hz : h 0 = p 0) (hi : i ≤ n) : Coupled g h p i := by
  induction i with
  | zero => exact Coupled.at_zero g hz
  | succ i ih => exact (ih (by omega)).next hg (he i hi)

theorem SameOutput.fits (he : SameOutput n g h p) (hg : Coherent g)
    (hz : Ends n h p) (hb : Balanced n h p) : Fits n (free g h) h p := by
  refine ⟨hz,?_⟩
  intro i hi hne
  have hc := he.coupled hg hz.1 hi
  apply Or.resolve_left (hc.turn.mp ?_) hne
  by_cases hit : i = n
  · subst i; simp only [emit,headAt,hz.2,hb.at_side]
  exact he i (by omega)

theorem Fits.terminal (hf : Fits n (free g h) h p) (hg : Coherent g) (b : Bool) :
    g b (mass h b n) = g b (mass p b n) := by
  have hc := hf.coupled hg (Nat.le_refl n)
  by_cases ht : free g h n
  · rw [← show headAt g h n (h n) = g b (mass h b n) from ?_,
      ← show headAt g p n (p n) = g b (mass p b n) from ?_]
    · exact hc.1
    · have hte := hc.tie.mp ht
      unfold free headAt at hte
      cases b <;> cases p n <;> simp_all [headAt]
    · unfold free headAt at ht
      cases b <;> cases h n <;> simp_all [headAt]
  have hs := hf.fixed n (by omega) ht
  have hh : h n = p n := by
    unfold step at hs
    rw [hf.ends.2] at hs
    simpa using hs
  exact (hc.head b b).mpr (Or.inr (by rw [hh]))

end Hughes.Cycle
