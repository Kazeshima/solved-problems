import WernerHolevo.Network

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

def Mark.plus (f : ℕ) (u : Mark) : Mark := ⟨f+u.freq,u.angle⟩

namespace Allocation

variable {A B : Type} {L : A → Mark} {R : B → Mark} {n m : ℕ}

theorem stack (h : Allocation L n) (k : Allocation R m) :
    Allocation (Sum.elim L (fun i => (R i).plus n)) (n+m) where
  bound := by
    rintro (a|b)
    · exact lt_of_lt_of_le (h.bound a) (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (k.bound b) n
  apart := by
    rintro (a|a) (b|b) hab he
    · exact h.apart _ _ (fun e => hab (congrArg Sum.inl e)) he
    · have h' := h.bound a
      change (L a).freq = n + (R b).freq at he
      omega
    · have h' := h.bound b
      change n + (R a).freq = (L b).freq at he
      omega
    exact k.apart _ _ (fun e => hab (congrArg Sum.inr e)) (Nat.add_left_cancel he)

theorem transport (h : Allocation L n) (f : A → B) (hf : Function.Surjective f)
    (he : ∀ i, R (f i) = L i) : Allocation R n where
  bound := by
    intro b
    obtain ⟨a,rfl⟩ := hf b
    rw [he]
    exact h.bound _
  apart := by
    intro i j
    obtain ⟨a,rfl⟩ := hf i
    obtain ⟨b,rfl⟩ := hf j
    rw [he,he]
    exact fun hab => h.apart _ _ fun e => hab (congrArg f e)

theorem embed (h : Allocation R n) (f : A → B) (hf : Function.Injective f)
    (he : ∀ i, L i = R (f i)) : Allocation L n where
  bound a := by rw [he]; exact h.bound _
  apart a b hab := by rw [he,he]; exact h.apart _ _ (mt (@hf a b) hab)

end Allocation

namespace Ports

abbrev Key (k : ℕ) := Fin k × Bool × Bool

variable {k : ℕ}

theorem turn_val (i : Fin k) : (finRotate k i).val = if i.val+1 < k then i.val+1 else 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [finRotate_succ_apply, Fin.val_add_one]
    have h : (Fin.last k).val = k := rfl
    split <;> split <;> omega

theorem separated (hk : 3 ≤ k) (i : Fin k) : finRotate k (finRotate k i) ≠ i := by
  intro hi
  have he := congrArg Fin.val hi
  simp only [turn_val] at he
  split_ifs at he <;> omega

def net (hk : 3 ≤ k) (base step : Fin k → Mark) : Network (Fin k) :=
  ⟨finRotate k,separated hk,base,step⟩

def cyclic (k : ℕ) (a b : Fin k × Bool) :=
  finRotate k a.1 = b.1 ∨ finRotate k b.1 = a.1

def A : Mark := ⟨1,4⟩
def B : Mark := ⟨0,8⟩

/-- Two consecutive edges of step pattern 1,0,1 fit four consecutive cells. -/
def four (e : Bool × Bool × Bool) : Mark :=
  let step := if e.1 then B else A
  let next := if e.1 then A else B
  addMark ⟨if e.1 then 2 else 0,0⟩
    (addMark (if e.2.1 then step else ⟨0,0⟩) (if e.2.2 then next else ⟨0,0⟩))

theorem four_alloc : Allocation four 4 := by
  apply Allocation.of_check
  unfold Allocation.check
  decide +kernel

end Ports

end WernerHolevo
