import ConvexGrowth.Long

/-! Disjointness of the editing intervals lets each marker pay a
width increase at most once. -/
namespace ConvexGrowth
open Finset

def PatchStep (S : ℕ) (I : Finset ℕ) (old new : ℕ → ℕ) :=
  (∀ t ∈ I, ∀ u ∈ I, u ≤ t+S) ∧
  (∀ t ∈ I, ∃ u ∈ I, new u ≤ old t+2) ∧
  (∀ t ∉ I, new t ≤ old t)

inductive MergeRun (S : ℕ) :
    List (Finset ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | start (cost) : MergeRun S [] cost cost
  | step {l I a b c} (edit : PatchStep S I a b)
      (rest : MergeRun S l b c) (sep : ∀ J ∈ l, Disjoint I J) :
      MergeRun S (I::l) a c

variable {l : List (Finset ℕ)} {I : Finset ℕ} {a b c : ℕ → ℕ} {S : ℕ}

theorem outside (hr : MergeRun S l a c) {t : ℕ} (ht : ∀ I ∈ l, t ∉ I) : c t ≤ a t := by
  induction hr with
  | start => exact le_rfl
  | @step l I a b c e _ _ ih =>
    exact (ih (fun J hJ => ht J (by simp [hJ]))).trans (e.2.2 t (ht I (by simp)))

theorem marker_adjustment (hr : MergeRun S l a c) (t : ℕ) :
    ∃ u, u ≤ t+S ∧ t ≤ u+S ∧ c u ≤ a t+2 := by
  induction hr with
  | start => exact ⟨t,by omega⟩
  | @step l I a b c e rest sep ih =>
    by_cases ht : t ∈ I
    · obtain ⟨u,hu,h⟩ := e.2.1 t ht
      have hh := outside rest (t:=u) (fun J hJ => disjoint_left.mp (sep J hJ) hu)
      exact ⟨u,e.1 t ht u hu,e.1 u hu t ht,hh.trans h⟩
    · obtain ⟨u,h₁,h₂,h₃⟩ := ih
      have := e.2.2 t ht
      exact ⟨u,h₁,h₂,by omega⟩

theorem sparse_patch {E E' R : Edges} {q h : ℕ} {p : ℕ → ℕ}
    (hp : Protected E R p q h) (hc : (cuts E' q).card ≤ R.card+2)
    (hq : q ∈ I) (hw : ∀ t ∈ I, ∀ u ∈ I, u ≤ t+S)
    (ho : ∀ t ∉ I, (cuts E' t).card ≤ (cuts E t).card)
    (hi : ∀ t ∈ I, t < q ∨ h ≤ t → (cuts E' t).card ≤ (cuts E t).card+2) :
    PatchStep S I (fun t => (cuts E t).card) (fun t => (cuts E' t).card) := by
  refine ⟨hw,?_,ho⟩
  intro t ht
  by_cases hn : t < q ∨ h ≤ t
  · exact ⟨t,ht,hi t ht hn⟩
  exact ⟨q,hq,strip_cut hp (by omega) (by omega) hc⟩

end ConvexGrowth
