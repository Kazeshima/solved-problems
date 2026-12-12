import ConvexLarge.Sort
import ConvexLarge.Words

/-! Any remaining letters after the full bins can be assigned to
one new terminal bin. -/
namespace ConvexLarge
open List LocalConvex

variable {m n J L : ℕ} {w : List ℕ}

theorem Word.histogram (hm : 0 < m) (h : Word J (n/m) m w) :
    Histogram m n (w ++ replicate (n%m) (n/m)) := by
  intro i
  rw [count_append]
  rcases lt_trichotomy i (n/m) with hi|hi|hi
  · rw [bucket_size hm hi, h.count _ hi]
    rw [count_eq_zero.mpr (by simp [mem_replicate,hi.ne]),Nat.add_zero]
  · subst i
    have hh : n/m ∉ w := fun hu => (lt_irrefl _) (h.lt _ hu)
    simp [last_size hm,count_eq_zero.mpr hh]
  have hh : i ∉ w := fun hu => (not_lt.mpr hi.le) (h.lt _ hu)
  rw [bucket_empty hi,count_eq_zero.mpr hh,count_eq_zero.mpr (by simp [mem_replicate,Ne.symm hi.ne])]
  rfl

theorem grow_tail (h : Good J (w++[L])) (hl : ∀ x ∈ w, x ≤ L) (r : ℕ) :
    Good J (w ++ replicate r L) := by
  induction w with
  | nil =>
    simp only [nil_append]
    intro l a b c s he
    have hx : ∀ x ∈ a::b::c::s, x=L := by
      intro x hx
      have hh : x ∈ replicate r L := by rw [he]; simp [hx]
      exact (mem_replicate.mp hh).2
    have := hx a (by simp)
    have := hx b (by simp)
    have := hx c (by simp)
    omega
  | cons a t ih =>
    rw [cons_append] at h ⊢
    have ht := ih h.tail (by intro x hx; exact hl x (by simp [hx]))
    match t with
    | [] =>
      have := hl a (by simp)
      match r with
      | 0 => exact good_short (by simp)
      | 1 => exact good_short (by simp)
      | r+2 =>
        simp only [nil_append,replicate_succ] at ht ⊢
        exact good_cons.mpr ⟨by omega,ht⟩
    | [b] =>
      cases r with
      | zero => exact good_short (by simp)
      | succ r =>
        rw [replicate_succ]
        exact good_cons.mpr ⟨(good_cons.mp h).1,ht⟩
    | b::c::t => exact good_cons.mpr ⟨(good_cons.mp h).1,ht⟩

theorem Word.pad (h : Word J L m w) (r : ℕ) : Good J (w ++ replicate r L) :=
  grow_tail h.good.tail (fun x hx => (h.lt x hx).le) r

end ConvexLarge
