import SparseWH.SquareSystem

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! Each local system has a short class missing a distinguished vertex.
The other classes contain it in a square. -/

variable {V R W S : Type} [Fintype V] [Fintype R] [Fintype W] [Fintype S]

structure Seed (V R : Type) [Fintype V] [Fintype R] where
  short : Light V
  long : R → Light (Option V)
  tip : ∀ a, ∃ i, (long i).M none (some a) ≠ 0
  pair : ∀ a b, short.M a b ≠ 0 ∨ ∃ i, (long i).M (some a) (some b) ≠ 0

def Seed.pull (D : Seed V R) (e : W ≃ V) (f : S ≃ R) : Seed W S where
  short := D.short.pull e
  long i := (D.long (f i)).pull (Equiv.optionCongr e)
  tip a := by
    obtain ⟨i,hi⟩ := D.tip (e a)
    obtain ⟨i,rfl⟩ := f.surjective i
    exact ⟨i,hi⟩
  pair a b := by
    rcases D.pair (e a) (e b) with h|⟨i,h⟩
    · exact Or.inl h
    obtain ⟨i,rfl⟩ := f.surjective i
    exact Or.inr ⟨i,h⟩

def Kit (n : ℕ) := Nonempty (Seed (Fin (4*n)) (Fin (2*n)))

theorem Kit.use {n : ℕ} (h : Kit n) (hv : Fintype.card V=4*n)
    (hr : Fintype.card R=2*n) : Nonempty (Seed V R) := by
  obtain ⟨D⟩ := h
  exact ⟨D.pull (Fintype.equivOfCardEq (by simpa using hv))
    (Fintype.equivOfCardEq (by simpa using hr))⟩

def restored (D : Seed V R) : Option V → Option V → Prop
  | none, none => True
  | some a, some b => D.short.M a b ≠ 0
  | _, _ => False

theorem Seed.ready (D : Seed V R) : Single (restored D) := by
  have g : Single (fun a b => D.short.M a b ≠ 0) := ⟨D.short,fun _ _ h => h⟩
  apply (g.join (Single.singles PUnit.{1})).along (Equiv.optionEquivSumPUnit.{0,0} V)
  rintro (_|a) (_|b) h
  · exact rfl
  · exact False.elim h
  · exact False.elim h
  exact h

theorem Seed.solve (D : Seed V R) (h : Fintype.card V=2*Fintype.card R) :
    Witness (Option V) 2 := by
  have hn : Fintype.card (Option V) ≠ 0 := by simp
  obtain ⟨Q,hQ⟩ := D.ready
  apply finish (Q.table hn) (fun i => (D.long i).table hn) (Q.thin hn)
    (fun i => (D.long i).thin hn)
  · rintro (_|a) (_|b)
    · exact Or.inl (hQ _ _ True.intro)
    · exact Or.inr (D.tip b)
    · obtain ⟨i,hi⟩ := D.tip a
      exact Or.inr ⟨i,by
        change (D.long i).M (some a) none ≠ 0
        rw [(D.long i).symm]
        exact hi⟩
    rcases D.pair a b with hab|hab
    · exact Or.inl (hQ _ _ hab)
    exact Or.inr hab
  simp [h]
  ring

theorem Kit.achieves {n : ℕ} (h : Kit n) : Achieves (4*n+1) 2 := by
  obtain ⟨D⟩ := h
  apply Witness.achieves (by omega)
  apply (D.solve (by simp;omega)).congr
  exact Fintype.equivOfCardEq (by simp)

end SparseWH
