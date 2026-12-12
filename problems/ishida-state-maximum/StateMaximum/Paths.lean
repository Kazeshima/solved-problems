import StateMaximum.Expansion

/-!
A trace is stored in reverse chronological order so its current
row set is at its head. We count all valid expansion histories,
then restrict the final set to the last level of the pruning.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum
abbrev Trace (α : Type) := List (Finset α)

namespace Trace
variable {α : Type} [DecidableEq α] [Fintype α]

def top (T : Trace α) := T.headD ∅

omit [DecidableEq α] [Fintype α] in
@[simp] theorem top_cons (A : Finset α) (T : Trace α) : top (A::T) = A := rfl

variable (L : ℕ → Level α) (H A : Finset α)

def possibilities (j : ℕ) (T : Trace α) :=
  univ.filter (fun B => (L j).Expansion H (top T) B)

def paths : ℕ → Finset (Trace α)
  | 0 => if Disjoint A H then {[A]} else ∅
  | j+1 => (paths j).biUnion (fun T => (possibilities L H (j+1) T).image (fun B => B::T))

@[simp] theorem mem_zero {T : Trace α} :
    T ∈ paths L H A 0 ↔ Disjoint A H ∧ T = [A] := by
  by_cases h : Disjoint A H <;> simp [paths,h]

theorem mem_step {T : Trace α} {j : ℕ} : T ∈ paths L H A (j+1) ↔
    ∃ V ∈ paths L H A j, ∃ B, (L (j+1)).Expansion H (top V) B ∧ T = B::V := by
  rw [paths,mem_biUnion]
  apply exists_congr
  intro V
  simp [possibilities,eq_comm]

variable {L H A} {T : Trace α} {j : ℕ}

theorem roots (ht : T ∈ paths L H A j) : A ⊆ top T := by
  induction j generalizing T with
  | zero =>
    obtain ⟨_,rfl⟩ := (mem_zero L H A).mp ht
    exact Subset.rfl
  | succ j ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    exact (ih hv).trans he.sub

theorem off (ht : T ∈ paths L H A j) : Disjoint (top T) H := by
  cases j with
  | zero =>
    obtain ⟨h,rfl⟩ := (mem_zero L H A).mp ht
    exact h
  | succ j =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    exact he.off

theorem size (ht : T ∈ paths L H A j) : (top T).card ≤ A.card * 2^j := by
  induction j generalizing T with
  | zero =>
    obtain ⟨_,rfl⟩ := (mem_zero L H A).mp ht
    simp
  | succ j ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    rw [pow_succ,← mul_assoc]
    exact he.grow.trans (Nat.mul_le_mul_right _ (ih hv))

theorem recover_base (ht : T ∈ paths L H A j) : (H ∪ top T) \ top T = H := by
  ext p
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_right.mp (off ht) h⟩⟩

variable (L H A)

theorem sum_step (j : ℕ) (f : Trace α → ℕ) :
    (∑ T ∈ paths L H A (j+1), f T) =
      ∑ V ∈ paths L H A j, ∑ B ∈ possibilities L H (j+1) V, f (B::V) := by
  rw [paths,sum_biUnion]
  · apply sum_congr rfl
    intro V _
    rw [sum_image]
    intro x _ y _ h
    exact (List.cons.inj h).1
  · intro T _ V _ hne
    apply disjoint_left.mpr
    intro t ht hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    obtain ⟨y,_,he⟩ := mem_image.mp hv
    exact hne (List.cons.inj he).2.symm

end Trace
end StateMaximum
