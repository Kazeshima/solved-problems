import Cycle.Graph
import Cycle.Wheel

/-!
# Small turn counts and empty sources
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

theorem mono_mask (hm : readSide (!a) m = []) : m = ink a (readSide a m) := by
  induction m with
  | nil => rfl
  | cons h m ih =>
    obtain ⟨b,x⟩ := h
    by_cases he : b = a
    · subst b
      cases a <;> simp at hm ⊢ <;> rw [←ih hm]
    rw [same_or_not he] at hm
    simp at hm

theorem jump_ink (u : List α) (a l r : Bool) :
    jumps l r (ink a u) ≤ bit (l != a) + bit (a != r) := by
  induction u generalizing l with
  | nil => cases l <;> cases a <;> cases r <;> simp [jumps,bit]
  | cons x u ih =>
    have := ih a
    simp only [ink_cons,jumps]
    simp at this
    omega

theorem jump_ink_before (u : List α) (l r : Bool) (m : Mask α) :
    jumps l r (ink l u ++ m) = jumps l r m := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [jumps,ih]

theorem empty_small (hm : readSide a m = []) (l r : Bool) : jumps l r m ≤ 2 := by
  have hh : readSide (!(!a)) m = [] := by simpa using hm
  rw [mono_mask hh]
  have := jump_ink (readSide (!a) m) (!a) l r
  have := bit_le (l != (!a))
  have := bit_le ((!a) != r)
  omega

theorem jumps_zero (h : jumps l r m = 0) : readSide (!l) m = [] := by
  induction m generalizing l with
  | nil => rfl
  | cons a m ih =>
    obtain ⟨b,x⟩ := a
    rw [jumps] at h
    have hh := ih (l:=b) (by omega)
    cases b <;> cases l <;> simp_all [bit]

def packed (l : Bool) (u v : List α) : Mask α :=
  if l then ink true u ++ ink false v else ink false v ++ ink true u

theorem packed_sources (l : Bool) (u v : List α) :
    ins (packed l u v) = u ∧ base (packed l u v) = v := by
  cases l <;> simp [packed,ins,base]

theorem packed_jumps (l r : Bool) (u v : List α) :
    jumps l r (packed l u v) ≤ 2 := by
  cases l
  · have := jump_ink u true false r
    have := bit_le (true != r)
    simp only [packed,Bool.false_eq_true,if_false,jump_ink_before]
    have hb : bit (false != true) = 1 := rfl
    omega
  · have := jump_ink v false true r
    have := bit_le (false != r)
    simp only [packed,if_true,jump_ink_before]
    have hb : bit (true != false) = 1 := rfl
    omega

theorem small_step (ha : Occurs l r u v n) (hl : 3 ≤ n) (hu : n ≤ 4) :
    Occurs l r u v (n-2) := by
  obtain ⟨m,hm₁,hm₂,_,rfl⟩ := ha
  obtain ⟨s,hs,hb⟩ := best_exists l r (packed l u v)
  obtain ⟨h₁,h₂⟩ := packed_sources l u v
  have hsu := hs.left.symm.trans h₁
  have hsv := hs.right.symm.trans h₂
  refine ⟨s,hsu,hsv,hb,?_⟩
  have hs₀ := hb _ hs.symm
  have := packed_jumps l r u v
  have := jump_parity m l r
  have := jump_parity s l r
  by_cases hz : jumps l r s = 0
  · have hside : readSide (!l) m = [] := by
      have hh := jumps_zero hz
      cases l
      · exact (hm₁.trans hsu.symm).trans hh
      · exact (hm₂.trans hsv.symm).trans hh
    have := empty_small hside l r
    omega
  omega

theorem empty_descend (hem : u = [] ∨ v = []) (l r : Bool) : HasStep l r u v := by
  rintro c ⟨m,hu,hv,_,rfl⟩ hc
  rcases hem with he | he
  · have := empty_small (a:=true) (hu.trans he) l r
    omega
  have := empty_small (a:=false) (hv.trans he) l r
  omega

theorem Reversible.descend (hh : Reversible u v) (l r : Bool) : HasStep l r u v := by
  cases u with
  | nil => exact empty_descend (Or.inl rfl) _ _
  | cons a u =>
    cases v with
    | nil => exact empty_descend (Or.inr rfl) _ _
    | cons b v =>
      obtain ⟨g,hg,hf⟩ := hh.streams
      exact hf.descend hg l r

theorem Reversible.exchange (hh : Reversible u v) : Exchange u v := by
  cases u with
  | nil =>
    intro k w hw hk
    obtain ⟨m,hu,_,_,_,hc⟩ := exact_mask hw hk
    have := empty_small (a:=true) hu false false
    rw [jump_even] at this
    omega
  | cons a u =>
    cases v with
    | nil =>
      intro k w hw hk
      obtain ⟨m,_,hv,_,_,hc⟩ := exact_mask hw hk
      have := empty_small (a:=false) hv false false
      rw [jump_even] at this
      omega
    | cons b v =>
      obtain ⟨g,hg,hf⟩ := hh.streams
      exact hf.exchange hg

theorem Reversible.interval (hh : Reversible u v) (ha : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k :=
  (hh.descend false false).interval ha

end Hughes.Cycle
