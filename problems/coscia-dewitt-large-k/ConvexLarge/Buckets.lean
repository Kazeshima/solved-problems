import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Range

/-! A list is uniquely specified by its sequence of bin labels
and the list of entries of each bin in occurrence order. -/
namespace ConvexLarge
open List

def bucket (m i : ℕ) (p : List ℕ) := p.filter fun x => x/m == i

variable {m n i x : ℕ} {p q : List ℕ}

theorem mem_bucket : x ∈ bucket m i p ↔ x ∈ p ∧ x/m=i := by
  simp [bucket]

theorem bucket_perm (hp : p ~ q) (m i : ℕ) : bucket m i p ~ bucket m i q :=
  hp.filter _

theorem perm_of_buckets (h : ∀ i, bucket m i p ~ bucket m i q) : p ~ q := by
  apply perm_iff_count.mpr
  intro x
  have hh := (h (x/m)).count_eq x
  unfold bucket at hh
  simpa only [count_filter (p:=fun y => y/m == x/m) (a:=x) (by simp)] using hh

theorem reconstruct (h : p.map (· /m)=q.map (· /m)) (hb : ∀ i, bucket m i p=bucket m i q) :
    p=q := by
  induction p generalizing q with
  | nil => simpa using h.symm
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      obtain ⟨hl,hr⟩ := cons.inj h
      have hh := hb (y/m)
      simp [bucket,hl] at hh
      obtain rfl := hh.1
      rw [ih hr]
      intro i
      specialize hb i
      by_cases he : x/m=i <;> simpa [bucket,he] using hb

theorem construct (m : ℕ) (w : List ℕ) (B : ℕ → List ℕ)
    (h : ∀ i, (B i).length=w.count i) (hb : ∀ i, ∀ x ∈ B i, x/m=i) :
    ∃ p : List ℕ, p.map (· /m)=w ∧ ∀ i, bucket m i p=B i := by
  induction w generalizing B with
  | nil =>
    refine ⟨[],rfl,fun i => ?_⟩
    symm; exact length_eq_zero_iff.mp (by simpa using h i)
  | cons a w ih =>
    obtain ⟨x,l,he⟩ : ∃ x l, B a=x::l := by
      have hh := h a
      cases ht : B a with
      | nil => simp [ht] at hh
      | cons x l => exact ⟨x,l,rfl⟩
    have hx := hb a x (by simp [he])
    have hn (i : ℕ) : (Function.update B a l i).length=w.count i := by
      specialize h i
      by_cases hi : a=i
      · subst i; simpa [he] using h
      simpa [hi,Ne.symm hi] using h
    have hf (i : ℕ) : ∀ y ∈ (Function.update B a l i), y/m=i := by
      by_cases hi : i=a
      · subst i; rw [Function.update_self]
        exact fun y hy => hb a y (by simp [he,hy])
      rw [Function.update_of_ne hi]
      exact hb i
    obtain ⟨p,hp,ht⟩ := ih _ hn hf
    refine ⟨x::p,by simp [hx,hp],fun i => ?_⟩
    by_cases hi : i=a
    · subst i
      simpa [bucket,hx,he] using congrArg (List.cons x) (ht a)
    simpa [bucket,hx,hi,Ne.symm hi] using ht i

end ConvexLarge
