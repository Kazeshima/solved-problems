import PoweredCatalan.Missing

/-! Entries attaining the inversion bound and the position of the
last such entry. The index k is zero-based, b is an absolute label. -/

namespace PoweredCatalan

def maxCount (k : ℕ) : Word → ℕ
  | [] => 0
  | x :: w => (if x = k then 1 else 0) + maxCount (k+1) w

def maxEnd (b k : ℕ) : Word → ℕ
  | [] => 0
  | x :: w => if x = k then max b (maxEnd (b+1) (k+1) w) else maxEnd (b+1) (k+1) w

variable {w : Word} {s : Trace} {k x n : ℕ}

theorem max_down (w : Word) (hk : 0 < k) (x : ℕ) :
    maxCount (k+1) w = maxCount k (down w) ∧ maxEnd x (k+1) w = maxEnd x k (down w) := by
  induction w generalizing k x with
  | nil => exact ⟨rfl,rfl⟩
  | cons y w ih =>
    obtain ⟨h,g⟩ := ih (k:=k+1) (by omega) (x+1)
    have he : y = k+1 ↔ y.pred = k := by rw [Nat.pred_eq_sub_one]; omega
    change maxCount (k+1) (y::w) = maxCount k (y.pred::down w) ∧
      maxEnd x (k+1) (y::w) = maxEnd x k (y.pred::down w)
    simp only [maxCount,maxEnd,h,g,he,eq_self_iff_true,and_self]

theorem unroll_cons (s : Trace) : ∃ w, unroll s = 0::w := by
  cases s with
  | nil => exact ⟨[],rfl⟩
  | cons z s => rcases z with ⟨x,o⟩; exact ⟨_,rfl⟩

theorem unroll_max (hs : Walk 1 s) (ha : labels s = List.range' x n)
    (hw : unroll s = 0::w) :
    maxCount 1 w = hits s ∧ maxEnd x 1 w = lastHit s := by
  induction n generalizing x s w with
  | zero =>
    have hh : s = [] := by simpa [labels] using ha
    subst s
    simp [unroll] at hw
    subst w
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.range'_succ] at ha
    cases s with
    | nil => simp at ha
    | cons z s =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons.injEq] at ha
      obtain ⟨rfl,he⟩ := ha
      rw [Walk] at hs
      obtain ⟨u,hu⟩ := unroll_cons s
      obtain ⟨hh,hp⟩ := ih hs.1 he hu
      obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
      have hh' : w = suffix s o := (List.cons.inj hw).2.symm
      rw [hu] at hd
      obtain ⟨t,ht,htd,_⟩ := head_of_mask hd
      rw [hm,stencil_head] at ht
      obtain ⟨h,g⟩ := max_down t (k:=1) (by decide) (y+1)
      rw [htd,hh] at h
      rw [htd,hp] at g
      have heq : (if hit o = 1 then 1 else 0) = hit o := by
        cases o with
        | leaf => rfl
        | join i b r => cases r <;> rfl
      rw [hh',ht,maxCount,maxEnd,h,g,heq]
      exact ⟨rfl,rfl⟩

theorem unroll_maxima (hs : Walk 1 s) (ha : labels s = List.range' 2 n) :
    maxCount 0 (unroll s) = 1 + hits s ∧ maxEnd 1 0 (unroll s) = max 1 (lastHit s) := by
  obtain ⟨u,hu⟩ := unroll_cons s
  obtain ⟨h,g⟩ := unroll_max hs ha hu
  rw [hu,maxCount,maxEnd]
  simp [h,g]

end PoweredCatalan
