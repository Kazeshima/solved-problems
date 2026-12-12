import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

/-!
Serial deferred acceptance on a balanced market with strict complete lists.

An event is the pair (proposer,receiver). This is equivalent to recording
the proposer and the index in its list. Smaller `ask` scores are preferred
by proposers. Larger `keep` scores are preferred by receivers. Only the
order of scores in each row or column matters.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching

abbrev Agent (n : ℕ) := Fin n
abbrev Event (n : ℕ) := Agent n × Agent n
abbrev History (n : ℕ) := Finset (Event n)

structure Market (n : ℕ) where
  ask : Event n → ℕ
  keep : Event n → ℕ
  ask_inj : ∀ {e f}, e.1 = f.1 → ask e = ask f → e = f
  keep_inj : ∀ {e f}, e.2 = f.2 → keep e = keep f → e = f

namespace Market

variable {n : ℕ} (I : Market n) {e f : Event n} {X Y T : History n}

/-- An earlier proposal of the same proposer. -/
def Earlier (f e : Event n) : Prop := f.1 = e.1 ∧ I.ask f < I.ask e

/-- A better proposal at the same receiver. -/
def Beats (g f : Event n) : Prop := g.2 = f.2 ∧ I.keep f < I.keep g

def Rejected (X : History n) (f : Event n) : Prop := ∃ g ∈ X, I.Beats g f

/-- Every preferred receiver has already seen and rejected this proposer.
Together with freshness this is the ordinary next-proposal rule. -/
def Ready (X : History n) (e : Event n) : Prop :=
  ∀ f, I.Earlier f e → f ∈ X ∧ I.Rejected X f

inductive Reach : History n → Prop
  | start : Reach ∅
  | step {X e} (old : Reach X) (fresh : e ∉ X) (can : I.Ready X e) :
      Reach (insert e X)

structure Terminal (T : History n) : Prop where
  reach : I.Reach T
  contains : ∀ {X : History n}, I.Reach X → X ⊆ T

def first : History n := univ.filter (fun e => ¬ ∃ f, I.Earlier f e)

def states : Finset (History n) := (univ : History n).powerset.filter I.Reach

def box (X : History n) : Finset (History n) := (I.first ∪ X).powerset.filter I.Reach

variable {I}

theorem Ready.mono (h : I.Ready X e) (hxy : X ⊆ Y) : I.Ready Y e := by
  intro f hf
  obtain ⟨hx, g, hg, hb⟩ := h f hf
  exact ⟨hxy hx, g, hxy hg, hb⟩

theorem Reach.previous (h : I.Reach X) (he : e ∈ X) : I.Ready X e := by
  induction h with
  | start => simp at he
  | @step X f _ _ can ih =>
    rcases mem_insert.mp he with rfl | he
    · exact can.mono (subset_insert _ _)
    · exact (ih he).mono (subset_insert _ _)

theorem Reach.before (h : I.Reach X) (he : e ∈ X) :
    ∃ Y, I.Reach Y ∧ Y ⊆ X ∧ e ∉ Y ∧ I.Ready Y e := by
  induction h with
  | start => simp at he
  | @step X f old fresh can ih =>
    rcases mem_insert.mp he with rfl | he
    · exact ⟨X, old, subset_insert _ _, fresh, can⟩
    · obtain ⟨Y, hy, sub, hn, hcan⟩ := ih he
      exact ⟨Y, hy, sub.trans (subset_insert _ _), hn, hcan⟩

theorem Reach.union (hx : I.Reach X) (hy : I.Reach Y) : I.Reach (X ∪ Y) := by
  induction hx with
  | start => simpa
  | @step X e _ _ can ih =>
    rw [insert_union]
    by_cases h : e ∈ X ∪ Y
    · rwa [insert_eq_of_mem h]
    · exact .step ih h (can.mono subset_union_left)

/-- Any reachable history with no enabled event includes every legal
history. In particular the terminal history is schedule independent. -/
theorem terminal_of_stopped (h : I.Reach T)
    (stop : ∀ e, I.Ready T e → e ∈ T) : I.Terminal T := by
  refine ⟨h, ?_⟩
  intro X hx
  induction hx with
  | start => exact empty_subset _
  | @step X e _ _ can ih => exact insert_subset (stop e (can.mono ih)) ih

theorem Terminal.closed (h : I.Terminal T) (can : I.Ready T e) : e ∈ T := by
  by_contra hn
  exact hn (h.contains (.step h.reach hn can) (mem_insert_self _ _))

theorem terminal_exists (I : Market n) : ∃ T, I.Terminal T := by
  have h0 : ∅ ∈ I.states := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .start⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image I.states card ⟨_, h0⟩
  have h : I.Reach T := (mem_filter.mp ht).2
  apply Exists.intro T
  apply terminal_of_stopped h
  intro e he
  by_contra hn
  have hnew : insert e T ∈ I.states :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), .step h hn he⟩
  have := hmax _ hnew
  rw [card_insert_of_not_mem hn] at this
  omega

theorem Terminal.unique (h : I.Terminal T) (h' : I.Terminal X) : T = X :=
  Subset.antisymm (h'.contains h.reach) (h.contains h'.reach)

@[simp] theorem mem_first : e ∈ I.first ↔ ¬ ∃ f, I.Earlier f e := by
  simp [first]

theorem first_ready (he : e ∈ I.first) : I.Ready X e :=
  fun f hf => False.elim ((mem_first.mp he) ⟨f, hf⟩)

theorem first_reach (h : X ⊆ I.first) : I.Reach X := by
  induction X using Finset.induction_on with
  | empty => exact .start
  | @insert e X hn ih =>
    exact .step (ih ((subset_insert _ _).trans h)) hn (first_ready (h (mem_insert_self _ _)))

theorem first_one (I : Market n) (p : Agent n) : ∃ e ∈ I.first, e.1 = p := by
  let row : History n := univ.filter fun e => e.1 = p
  have h0 : (p,p) ∈ row := by simp [row]
  obtain ⟨e, he, hmin⟩ := exists_min_image row I.ask ⟨_, h0⟩
  have hp := (mem_filter.mp he).2
  refine ⟨e, mem_first.mpr ?_, hp⟩
  rintro ⟨f, hfe, hlt⟩
  exact (not_lt_of_ge (hmin f (mem_filter.mpr ⟨mem_univ _, hfe.trans hp⟩))) hlt

theorem first_unique (he : e ∈ I.first) (hf : f ∈ I.first) (hp : e.1 = f.1) :
    e = f := by
  apply I.ask_inj hp
  rcases lt_trichotomy (I.ask e) (I.ask f) with h | h | h
  · exact False.elim (mem_first.mp hf ⟨e, hp, h⟩)
  · exact h
  · exact False.elim (mem_first.mp he ⟨f, hp.symm, h⟩)

@[simp] theorem first_card (I : Market n) : I.first.card = n := by
  have h : I.first.image Prod.fst = univ := by
    ext p
    simpa using I.first_one p
  have inj : Set.InjOn Prod.fst (↑I.first : Set (Event n)) :=
    fun _ ha _ hb hp => first_unique ha hb hp
  rw [← card_image_iff.mpr inj, h]
  simp

theorem Terminal.first_subset (h : I.Terminal T) : I.first ⊆ T :=
  h.contains (first_reach (Subset.refl _))

theorem mem_box : Y ∈ I.box X ↔ Y ⊆ I.first ∪ X ∧ I.Reach Y := by
  simp [box]

theorem Terminal.box_eq (h : I.Terminal T) : I.box T = I.states := by
  ext X
  rw [mem_box]
  constructor
  · exact fun g => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), g.2⟩
  · intro hx
    have hr := (mem_filter.mp hx).2
    exact ⟨(h.contains hr).trans subset_union_right, hr⟩

end Market
end StableMatching
