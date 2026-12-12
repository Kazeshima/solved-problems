import LastEntry.Coefficients

/-! A rise cannot be followed later by a letter smaller than its
bottom. We cut immediately after a weak suffix minimum. -/

namespace LastEntry
open PoweredCatalan

def No120 : Word → Prop
  | [] => True
  | [_] => True
  | a::b::s => (a < b → ∀ i ∈ s, a ≤ i) ∧ No120 (b::s)

def Above (x : ℕ) (s : Word) : Prop := ∀ i ∈ s, x < i

variable {a b k x : ℕ} {u w s : Word}

theorem no120_spec (u : Word) :
    No120 u ↔ ∀ (p : Word) a b (s : Word), u = p ++ a::b::s →
      a < b → ∀ i ∈ s, a ≤ i := by
  induction u with
  | nil => simp [No120]
  | cons x u ih =>
    cases u with
    | nil =>
      simp only [No120,true_iff]
      intro p a b s h
      have hh := congrArg List.length h
      simp only [List.length_cons,List.length_append,List.length_nil] at hh
      omega
    | cons y u =>
      rw [No120,ih]
      constructor
      · rintro ⟨hl,hr⟩ (_|⟨z,p⟩) a b s h
        · simp only [List.nil_append,List.cons.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact hl
        · exact hr p a b s (List.cons.inj h).2
      · intro h
        exact ⟨h [] x y u rfl, fun p a b s e =>
          h (x::p) a b s (by rw [List.cons_append,e])⟩

theorem bound_append (k : ℕ) (u w : Word) :
    Bound k (u ++ w) ↔ Bound k u ∧ Bound (k+u.length) w := by
  induction u generalizing k with
  | nil => simp [Bound]
  | cons a u ih =>
    simp only [List.cons_append,Bound,ih,List.length_cons,and_assoc]
    rw [show k+1+u.length = k+(u.length+1) by omega]

theorem cut_weak (p : Word) (h : ∀ i ∈ s, x ≤ i) :
    No120 (p ++ x::s) ↔ No120 (p ++ [x]) ∧ No120 s := by
  induction p with
  | nil =>
    cases s with
    | nil => simp [No120]
    | cons a s =>
      rw [List.nil_append,List.nil_append,No120,No120]
      exact and_congr_left' (iff_true_intro fun _ i hi => h i (.tail _ hi))
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [List.cons_append,List.nil_append,No120, List.not_mem_nil,false_implies,
        implies_true,true_and] at ih ⊢
      exact ⟨fun g => ih.mp g.2,fun g => ⟨fun ha i hi => ha.le.trans (h i hi),ih.mpr g⟩⟩
    | cons b p =>
      simp only [List.cons_append] at ih ⊢
      conv_rhs => lhs; rw [No120]
      rw [No120,ih,and_assoc]
      apply and_congr_left'
      constructor
      · intro g ha i hi
        rcases List.mem_append.mp hi with hp | he
        · exact g ha i (List.mem_append_left _ hp)
        · rw [List.mem_singleton.mp he]
          exact g ha x (List.mem_append_right _ (.head _))
      · intro g ha i hi
        have hx := g ha x (List.mem_append_right _ (.head _))
        rcases List.mem_append.mp hi with hp | he
        · exact g ha i (List.mem_append_left _ hp)
        rcases List.mem_cons.mp he with rfl | hs
        · exact hx
        · exact hx.trans (h i hs)

theorem cut_end (hu : u ≠ []) (hs : ∀ i ∈ s, u.getLastD 0 ≤ i) :
    No120 (u ++ s) ↔ No120 u ∧ No120 s := by
  induction u using List.reverseRecOn with
  | nil => contradiction
  | append_singleton p x _ =>
    rw [List.getLastD_concat] at hs
    rw [List.append_assoc,List.singleton_append]
    exact cut_weak p hs

theorem cut_drop (h : Above x w) :
    No120 (w ++ [x]) ↔ w.Pairwise (· ≥ ·) := by
  induction w with
  | nil => simp [No120]
  | cons a w ih =>
    have hx := h a (.head _)
    have ht := ih (fun i hi => h i (.tail _ hi))
    cases w with
    | nil => simp [No120,show ¬ a < x by omega]
    | cons b w =>
      rw [List.cons_append,List.cons_append,No120,List.pairwise_cons]
      rw [List.cons_append] at ht
      rw [ht,and_congr_left_iff]
      intro hd
      constructor
      · intro hr
        have ha : b ≤ a := by
          by_contra hn
          exact (not_le_of_gt hx) (hr (by omega) x (List.mem_append_right _ (.head _)))
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        · exact (List.pairwise_cons.mp hd).1 i hi |>.trans ha
      · intro hr hl
        exact False.elim ((not_le_of_gt hl) (hr b (.head _)))

end LastEntry
