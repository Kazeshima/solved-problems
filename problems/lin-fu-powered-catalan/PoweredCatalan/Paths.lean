import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Tauto

/-!
Arity histories, listed in *increasing* label order. An operation is
performed after everything in the tail. A merge consumes b+1 units,
leaving i free units on its left and r on its right.
-/

namespace PoweredCatalan

abbrev Word := List ℕ

inductive Op
  | leaf
  | join (i b r : ℕ)
  deriving DecidableEq, Repr

open Op Finset
abbrev Event := ℕ × Op
abbrev Trace := List Event

def Fits (k : ℕ) : Op → Prop
  | leaf => True
  | join i b r => i + b + r + 1 = k

def act (k : ℕ) : Op → ℕ
  | leaf => k+1
  | join i _ r => i + r + 1

def labels (w : Trace) : Word := w.map Prod.fst

def width (c : ℕ) : Trace → ℕ
  | [] => c
  | (_,o)::s => act (width c s) o

def Walk (c : ℕ) : Trace → Prop
  | [] => True
  | (_,o)::s => Walk c s ∧ Fits (width c s) o

theorem width_pos {s : Trace} {c : ℕ} (h : 0 < c ∨ s ≠ []) : 0 < width c s := by
  cases s with
  | nil => simpa [width] using h
  | cons z s =>
    rcases z with ⟨x,o⟩
    cases o <;> simp [width,act]

theorem width_zero {s : Trace} : width 0 s = 0 ↔ s = [] := by
  constructor
  · intro h
    by_contra hn
    exact (Nat.ne_of_gt (width_pos (.inr hn))) h
  · rintro rfl
    rfl

def choices (k : ℕ) : Finset Op :=
  insert leaf (((range k ×ˢ range k).filter (fun z => z.1 + z.2 < k)).image
      (fun z => join z.1 z.2 (k - (z.1+z.2+1))))

@[simp] theorem mem_choices {o : Op} {k : ℕ} : o ∈ choices k ↔ Fits k o := by
  cases o with
  | leaf => simp [choices,Fits]
  | join i b r =>
    simp [choices,Fits]
    omega

def paths (c : ℕ) : Word → Finset Trace
  | [] => {[]}
  | x::a => (paths c a).biUnion fun s =>
    (choices (width c s)).image (fun o => (x,o)::s)

variable {a : Word} {s : Trace} {c x : ℕ} {o : Op}

@[simp] theorem labels_nil : labels [] = [] := rfl
@[simp] theorem labels_cons : labels ((x,o)::s) = x :: labels s := rfl
@[simp] theorem length_labels (w : Trace) : (labels w).length = w.length := by
  simp [labels]

theorem mem_paths : s ∈ paths c a ↔ labels s = a ∧ Walk c s := by
  induction a generalizing s with
  | nil =>
    cases s with
    | nil => simp [paths,Walk]
    | cons z s => rcases z with ⟨x,o⟩; simp [paths]
  | cons x a ih =>
    rw [paths,mem_biUnion]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨o,ho,rfl⟩ := mem_image.mp h
      rw [ih] at hs
      exact ⟨by rw [labels_cons,hs.1],hs.2,mem_choices.mp ho⟩
    · rintro ⟨he,h⟩
      cases s with
      | nil => simp at he
      | cons z s =>
        rcases z with ⟨y,o⟩
        obtain ⟨rfl,hsa⟩ := List.cons.inj he
        rw [Walk] at h
        exact ⟨s,ih.mpr ⟨hsa,h.1⟩,mem_image.mpr ⟨o,mem_choices.mpr h.2,rfl⟩⟩

theorem step_sum {G : Type} [AddCommMonoid G] (f : Trace → G) :
    ∑ w ∈ paths c (x::a), f w =
      ∑ w ∈ paths c a, ∑ u ∈ choices (width c w), f ((x,u)::w) := by
  rw [paths, sum_biUnion]
  · apply sum_congr rfl
    intro w _
    apply sum_image
    intro p _ q _ h
    exact (Prod.mk.inj (List.cons.inj h).1).2
  · intro u _ v _ h
    apply Finset.disjoint_left.mpr
    intro w hw hv
    obtain ⟨_,_,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,he⟩ := mem_image.mp hv
    exact h (List.cons.inj he).2.symm

def closed (a : Word) : Finset Trace := (paths 1 a).filter (fun w => width 1 w = 1)

theorem mem_closed : s ∈ closed a ↔ labels s = a ∧ Walk 1 s ∧ width 1 s = 1 := by
  simp only [closed,mem_filter,mem_paths,and_assoc]

def rootStep (k : ℕ) : Op := join 0 (k-1) 0

def close (x : ℕ) (s : Trace) : Trace := (x,rootStep (width 1 s))::s

theorem fits_root (k : ℕ) (h : 0 < k) : Fits k (rootStep k) := by
  simp only [rootStep,Fits]
  omega

theorem one_iff (k : ℕ) (h : 0 < k) :
    Fits k o ∧ act k o = 1 ↔ o = rootStep k := by
  cases o <;> simp [act,Fits,rootStep] <;> omega

theorem closed_cons : closed (x::a) = (paths 1 a).image (close x) := by
  ext w
  rw [mem_closed,mem_image]
  constructor
  · rintro ⟨he,hv,hw⟩
    cases w with
    | nil => simp at he
    | cons z w =>
      rcases z with ⟨y,o⟩
      obtain ⟨rfl,hwa⟩ := List.cons.inj he
      rw [Walk] at hv
      have hh := (one_iff _ (width_pos (.inl (by decide : 0 < 1))) (o:=o)).mp ⟨hv.2,hw⟩
      exact ⟨w,mem_paths.mpr ⟨hwa,hv.1⟩,by rw [close,hh]⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨h1,h2⟩ := mem_paths.mp hw
    exact ⟨by rw [close,labels_cons,h1],⟨h2,fits_root _ (width_pos (.inl (by decide)))⟩,rfl⟩

theorem close_injective (x : ℕ) : Function.Injective (close x) :=
  fun _ _ h => (List.cons.inj h).2

end PoweredCatalan
