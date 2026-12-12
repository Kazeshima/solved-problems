import WernerHolevo.Fourier

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Packet

variable {V W : Type} [Fintype V] [Fintype W]

theorem covers_symm {P : Packet V} {a b : V} (h : P.covers a b) : P.covers b a := by
  rw [covers, P.valid.symm b a]
  exact h

def pull (P : Packet W) (e : V ≃ W) : Packet V where
  chart a b := P.chart (e a) (e b)
  valid := {
    symm := fun a b => P.valid.symm _ _
    gram := by
      intro t z hz a c
      rw [e.sum_comp (fun b => (P.chart (e a) b).atPhase t z *
        conj ((P.chart (e c) b).atPhase t z)), P.valid.gram t z hz]
      simp
    bound := by
      intro a b h
      rw [Fintype.card_congr e]
      exact P.valid.bound _ _ h
    weight := by
      intro a b h
      rw [P.valid.weight _ _ h]
      simp
    orth := by
      intro a b c d ha hc he hd
      apply P.valid.orth _ _ _ _ ha hc he
      simpa [Same] using hd
  }

@[simp] theorem pull_covers (P : Packet W) (e : V ≃ W) (a b) :
    (P.pull e).covers a b ↔ P.covers (e a) (e b) := Iff.rfl

def push (P : Packet V) (e : V ≃ W) := P.pull e.symm

@[simp] theorem push_covers (P : Packet V) (e : V ≃ W) (a b) :
    (P.push e).covers (e a) (e b) ↔ P.covers a b := by simp [push]

def block (P : Packet V) (Q : Packet W) : Chart (V ⊕ W)
  | .inl a, .inl b => P.chart a b
  | .inr a, .inr b => (Q.chart a b).bump (Fintype.card V)
  | _, _ => Slot.empty

theorem block_valid (P : Packet V) (Q : Packet W) :
    Valid (P.block Q) (Fintype.card (V ⊕ W)) where
  symm := by
    rintro (a|a) (b|b)
    · exact P.valid.symm a b
    · rfl
    · rfl
    · simp [block, Q.valid.symm a b]
  gram := by
    rintro t z hz (a|a) (c|c)
    · simp [Fintype.sum_sum_type, block, P.valid.gram t z hz]
    · simp [Fintype.sum_sum_type, block]
    · simp [Fintype.sum_sum_type, block]
    simp only [Fintype.sum_sum_type, block, Slot.bump_value, Slot.empty_value, map_zero,
      mul_zero, sum_const_zero, zero_add, Sum.inr.injEq]
    rw [← Q.valid.gram t z hz]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul, mul_mul_mul_comm, show z ^ Fintype.card V * conj (z ^ Fintype.card V) = 1
      from hz.pow _, mul_one]
  bound := by
    rintro (a|a) (b|b) ha
    · rw [Fintype.card_sum]
      exact lt_of_lt_of_le (P.valid.bound _ _ ha) (Nat.le_add_right _ _)
    · exact (Slot.empty_dead ha).elim
    · exact (Slot.empty_dead ha).elim
    · simp only [block, Slot.bump_freq, Fintype.card_sum]
      have := Q.valid.bound a b ha
      omega
  weight := by
    rintro (a|a) (b|b) h
    · simp only [block, Sum.inl.injEq]
      exact P.valid.weight _ _ h
    · exact (Slot.empty_dead h).elim
    · exact (Slot.empty_dead h).elim
    simp only [block, Slot.bump_inner, Sum.inr.injEq]
    exact Q.valid.weight _ _ h
  orth := by
    rintro (a|a) (b|b) (c|c) (d|d) ha hc he hd <;>
      simp only [block, Slot.empty_dead, Slot.bump_live, Slot.bump_freq, Slot.bump_inner] at *
    · exact P.valid.orth _ _ _ _ ha hc he (by simpa [Same] using hd)
    · have := P.valid.bound _ _ ha
      omega
    · have := P.valid.bound _ _ hc
      omega
    · exact Q.valid.orth _ _ _ _ ha hc (Nat.add_right_cancel he) (by simpa [Same] using hd)

def join (P : Packet V) (Q : Packet W) : Packet (V ⊕ W) :=
  ⟨P.block Q, P.block_valid Q⟩

@[simp] theorem join_left (P : Packet V) (Q : Packet W) (a b) :
    (P.join Q).covers (.inl a) (.inl b) ↔ P.covers a b := Iff.rfl

@[simp] theorem join_right (P : Packet V) (Q : Packet W) (a b) :
    (P.join Q).covers (.inr a) (.inr b) ↔ Q.covers a b := Iff.rfl

end Packet

end WernerHolevo
