import SemiBaxter.TraceFlip

/-! Translate a pair of entries on the rise list back to ordinary adjacent factors. -/

namespace SemiBaxter.Trace

def adjacent (x y : ℕ) (w : Word) : Prop :=
  ∃ l r, w = l ++ x :: y :: r

def factors (x y z t : ℕ) (w : Word) : Prop :=
  ∃ l m r, w = l ++ x :: y :: (m ++ z :: t :: r)

variable {a b x y z t : ℕ} {w : Word}

theorem adjacent_start :
    adjacent x y (a :: w) ↔ (x = a ∧ ∃ q, w = y :: q) ∨ adjacent x y w := by
  constructor
  · rintro ⟨l,r,he⟩
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact .inl ⟨rfl,_,rfl⟩
    | cons h l => exact .inr ⟨l,r,(List.cons.inj he).2⟩
  · rintro (⟨rfl,q,rfl⟩ | ⟨l,r,rfl⟩)
    · exact ⟨[],q,rfl⟩
    · exact ⟨a :: l,r,rfl⟩

theorem factors_start :
    factors x y z t (a :: b :: w) ↔
      ((x,y) = (a,b) ∧ adjacent z t w) ∨ factors x y z t (b :: w) := by
  constructor
  · rintro ⟨l,m,r,he⟩
    cases l with
    | nil =>
      obtain ⟨rfl,hh⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := List.cons.inj hh
      exact .inl ⟨rfl,m,r,rfl⟩
    | cons h l => exact .inr ⟨l,m,r,(List.cons.inj he).2⟩
  · rintro (⟨hp,m,r,rfl⟩ | ⟨l,m,r,he⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact ⟨[],m,r,rfl⟩
    · exact ⟨a :: l,m,r,congrArg (a :: ·) he⟩

theorem adjacent_iff (hx : x < y) (v : Word) :
    adjacent x y v ↔ (x,y) ∈ rises v := by
  induction v with
  | nil => simp [adjacent,rises]
  | cons a v ih =>
    rw [adjacent_start,ih]
    cases v with
    | nil => simp [rises]
    | cons b w =>
      rw [rises]
      by_cases h : a < b
      · simp [h,eq_comm]
      · have hn : x = a → y ≠ b := by omega
        rw [if_neg h]
        simp only [List.cons.injEq, exists_and_right, exists_eq', and_true]
        exact or_iff_right (fun g => hn g.1 g.2.choose_spec.1.symm)

theorem factors_iff (hx : x < y) (hz : z < t) (hne : y ≠ z) (v : Word) :
    factors x y z t v ↔ [(x,y),(z,t)].Sublist (rises v) := by
  induction v with
  | nil => simp [factors,rises]
  | cons a v ih =>
    cases v with
    | nil =>
      have hn : ¬ factors x y z t [a] := by
        rintro ⟨l,m,r,h⟩
        have := congrArg List.length h
        simp at this
        omega
      simp [hn,rises]
    | cons b w =>
      rw [factors_start,ih,rises]
      by_cases h : a < b
      · rw [if_pos h,List.sublist_cons_iff]
        by_cases he : (x,y) = (a,b)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          have hd : adjacent z t (y :: w) ↔ adjacent z t w := by
            rw [adjacent_start]
            simp [hne.symm]
          rw [← hd, adjacent_iff hz]
          simp [List.singleton_sublist,or_comm]
        · simp only [List.cons.injEq,he,false_and,exists_false,or_false,false_or]
      · have he : (x,y) ≠ (a,b) := by
          intro hxy
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
          contradiction
        simp only [if_neg h,he,false_and,false_or]

end SemiBaxter.Trace
