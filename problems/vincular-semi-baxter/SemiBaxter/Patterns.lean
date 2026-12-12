import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
The four predicates are written directly in terms of an adjacent pair.
For 3-2-14 we work with the reversed word (pattern 41-2-3).
All comparisons are strict. An ordered pair in the suffix is a sublist,
so its entries need not be adjacent.
-/

namespace SemiBaxter

abbrev Word := List ℕ

inductive Family where
  | A
  | B
  deriving DecidableEq

open Family

/-- Which end of the adjacent pair receives the new extremum? -/
inductive Side where
  | after
  | before
  deriving DecidableEq

open Side

def high (f : Family) (z x : ℕ) : Prop :=
  match f with
  | A => x < z
  | B => z < x

def Extreme (f : Family) (z : ℕ) (w : Word) : Prop := ∀ x ∈ w, high f z x

def Witness (f : Family) (l : Word) (u v : ℕ) (r : Word) : Prop :=
  match f with
  | A => ∃ a ∈ l, ∃ b ∈ r, u < a ∧ a < b ∧ b < v
  | B => ∃ a b, [a,b].Sublist r ∧ v < a ∧ a < b ∧ b < u

def violation (f : Family) (s : Side) (l : Word) (x y : ℕ) (r : Word) : Prop :=
  match s with
  | after => Witness f l x y r
  | before => Witness f l y x r

def Avoid (f : Family) (s : Side) (w : Word) : Prop :=
  ∀ l x y r, w = l ++ x :: y :: r → ¬ violation f s l x y r

def active (f : Family) (l : Word) (u : ℕ) (r : Word) : Prop :=
  match f with
  | A => ¬ ∃ a ∈ l, ∃ b ∈ r, u < a ∧ a < b
  | B => ¬ ∃ a b, [a,b].Sublist r ∧ a < b ∧ b < u

def marked (f : Family) (l : Word) (u : ℕ) (r : Word) : Prop :=
  match f with
  | A => ∀ a ∈ l, a ≤ u
  | B => ∀ b ∈ r, u ≤ b

@[simp] theorem extreme_nil (f : Family) (z : ℕ) : Extreme f z [] := by
  simp [Extreme]

@[simp] theorem extreme_cons {f : Family} {z x : ℕ} {l : Word} :
    Extreme f z (x :: l) ↔ high f z x ∧ Extreme f z l := by
  simp [Extreme]

@[simp] theorem extreme_append {f : Family} {z : ℕ} {l r : Word} :
    Extreme f z (l ++ r) ↔ Extreme f z l ∧ Extreme f z r := by
  simp [Extreme, List.mem_append, forall_and, or_imp]

theorem Extreme.fresh {f : Family} {z : ℕ} {w : Word} (h : Extreme f z w) :
    z ∉ w := by
  intro hz
  have hn := h z hz
  cases f <;> simp [high] at hn

theorem marked_active {f : Family} {l r : Word} {u : ℕ} (h : marked f l u r) :
    active f l u r := by
  cases f with
  | A =>
    rintro ⟨a, ha, b, _, hua, _⟩
    exact (not_lt.mpr (h a ha)) hua
  | B =>
    rintro ⟨a,b,hab,_,hbu⟩
    exact (not_lt.mpr (h b (hab.subset (by simp)))) hbu

theorem extreme_marked {f : Family} {z : ℕ} {l r : Word}
    (h : Extreme f z (l ++ r)) : marked f l z r := by
  rw [extreme_append] at h
  cases f with
  | A => exact fun a ha => Nat.le_of_lt (h.1 a ha)
  | B => exact fun a ha => Nat.le_of_lt (h.2 a ha)

theorem subpair_split {α : Type} {a b : α} {l r : List α} :
    [a,b].Sublist (l ++ r) ↔ [a,b].Sublist l ∨ (a ∈ l ∧ b ∈ r) ∨ [a,b].Sublist r := by
  constructor
  · intro h
    obtain ⟨p,q,hpq,hp,hq⟩ := List.sublist_append_iff.mp h
    rcases List.cons_eq_append_iff.mp hpq with ⟨rfl,rfl⟩ | ⟨p',rfl,hb⟩
    · exact .inr (.inr hq)
    rcases List.cons_eq_append_iff.mp hb with ⟨rfl,rfl⟩ | ⟨p'',rfl,hpq'⟩
    · exact .inr (.inl ⟨List.singleton_sublist.mp hp, List.singleton_sublist.mp hq⟩)
    have ht := List.append_eq_nil_iff.mp hpq'.symm
    rw [ht.1] at hp
    exact .inl hp
  · rintro (hl | ⟨hl,hr⟩ | hr)
    · exact hl.trans (List.sublist_append_left l r)
    · exact (List.singleton_sublist.mpr hl).append (List.singleton_sublist.mpr hr)
    · exact hr.trans (List.sublist_append_right l r)

theorem subpair_insert {a b z : ℕ} {l r : Word} :
    [a,b].Sublist (l ++ z :: r) ↔
      [a,b].Sublist (l ++ r) ∨ (a ∈ l ∧ b = z) ∨ (a = z ∧ b ∈ r) := by
  rw [subpair_split, subpair_split]
  have hc : [a,b].Sublist (z :: r) ↔ [a,b].Sublist r ∨ a = z ∧ b ∈ r := by
    rw [List.sublist_cons_iff]
    simp [List.singleton_sublist]
  rw [hc, List.mem_cons]
  tauto

end SemiBaxter
