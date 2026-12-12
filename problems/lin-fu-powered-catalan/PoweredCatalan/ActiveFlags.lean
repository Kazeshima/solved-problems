import PoweredCatalan.Active

/-! Exact flag positions as a set of record values. -/

namespace PoweredCatalan
open Op Finset
open scoped Classical

variable {x n M j : ℕ} {s : Trace} {o : Op}

def markedAt (x : ℕ) (s : Trace) : Prop := ∃ o, (x,o) ∈ s ∧ flag o

theorem marked_cons (x j : ℕ) (o : Op) (s : Trace) :
    markedAt j ((x,o)::s) ↔ (j=x ∧ flag o) ∨ markedAt j s := by
  simp only [markedAt,List.mem_cons,Prod.mk.injEq,or_and_right,exists_or]
  constructor
  · rintro (⟨a,⟨e,rfl⟩,h⟩|h)
    · exact .inl ⟨e,h⟩
    · exact .inr h
  · rintro (⟨rfl,h⟩|h)
    · exact .inl ⟨o,⟨rfl,rfl⟩,h⟩
    · exact .inr h

theorem unmarked (he : x ∉ labels s) : ¬ markedAt x s := by
  rintro ⟨o,ho,_⟩
  exact he (List.mem_map.mpr ⟨(x,o),ho,rfl⟩)

theorem unroll_high (hs : Walk 1 s) (ha : labels s = List.range' x n) (j : ℕ) :
    Active (j+1) (unroll s) ↔ markedAt (x+j) s := by
  induction n generalizing x s j with
  | zero =>
    have hh : s = [] := by simpa [labels] using ha
    subst s
    simp [unroll,Active,markedAt]
  | succ n ih =>
    rw [List.range'_succ] at ha
    cases s with
    | nil => simp at ha
    | cons z s =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons.injEq] at ha
      obtain ⟨rfl,he⟩ := ha
      rw [Walk] at hs
      obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
      change Active (j+1) (0::suffix s o) ↔ _
      rw [active_cons (by omega : 0 ≠ j+1),marked_cons]
      cases j with
      | zero =>
        have hn : y ∉ labels s := by rw [he,List.mem_range'_1]; omega
        rw [active_mask,hm,active_stencil]
        simp [unmarked hn]
      | succ j =>
        rw [active_step _ (Nat.succ_pos j),hd,ih hs.1 he j]
        simp [show y+1+j ≠ y by omega,show y + (j+1) = y+1+j by omega]

theorem unroll_active (hs : Walk 1 s) (ha : labels s = List.range' 2 n) (j : ℕ) :
    Active j (unroll s) ↔ markedAt (j+1) (close 1 s) := by
  rw [close,marked_cons]
  cases j with
  | zero =>
    have hn : 1 ∉ labels s := by rw [ha,List.mem_range'_1]; omega
    rw [active_zero,unroll_zero hs]
    have hh : 0 < width 1 s := width_pos (.inl (by decide))
    simp only [zero_add,eq_self_iff_true,true_and,unmarked hn,or_false,rootStep]
    cases he : width 1 s - 1 with
    | zero => simp [flag]; omega
    | succ k => simp [flag]; omega
  | succ j =>
    rw [unroll_high hs ha]
    simp [show 2+j ≠ 1 by omega,show j+1+1 = 2+j by omega]

noncomputable def early (w : Word) : Finset ℕ :=
  ((range (mex w)).filter (fun j => Active j w)).image Nat.succ

theorem unroll_flags (hs : Walk 1 s) (ha : labels s = List.range' 2 n) :
    early (unroll s) = flags (mex (unroll s)+1) (close 1 s) := by
  ext i
  rw [early,flags_mem]
  change i ∈ _ ↔ i < mex (unroll s) + 1 ∧ markedAt i (close 1 s)
  cases i with
  | zero =>
    have hn : 0 ∉ labels (close 1 s) := by
      rw [close,labels_cons,ha,List.mem_cons,List.mem_range'_1]
      omega
    simp [unmarked hn]
  | succ j =>
    simp [unroll_active hs ha]

end PoweredCatalan
