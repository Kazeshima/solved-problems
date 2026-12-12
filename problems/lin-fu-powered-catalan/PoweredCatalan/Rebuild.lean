import PoweredCatalan.Stencils

/-! Reconstruction and the two ends of the binary mask. -/

namespace PoweredCatalan
open Op

def decorate : Word → Word → Word
  | [], _ => []
  | 0 :: w, z => z.headD 0 :: decorate w z.tail
  | (x+1)::w, z => (x+2) :: decorate w z

variable {x y k a b : ℕ} {u w z : Word} {o : Op}

theorem recovered_word (u : Word) : decorate (down u) (mask u) = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    match x with
    | 0 | 1 | _+2 => simp [down,mask,decorate] at ih ⊢; exact ih

theorem recover_parts (hz : Binary z) (hl : z.length = w.count 0) :
    down (decorate w z) = w ∧ mask (decorate w z) = z := by
  induction w generalizing z with
  | nil =>
    have he : z = [] := List.length_eq_zero_iff.mp hl
    subst z
    trivial
  | cons x w ih =>
    cases x with
    | zero =>
      cases z with
      | nil => simp at hl
      | cons y z =>
        have hh := hz _ (.head _)
        have hb : Binary z := fun i hi => hz i (.tail _ hi)
        simp at hl
        obtain ⟨hd,hm⟩ := ih hb hl
        have hy : y.pred = 0 := by rw [Nat.pred_eq_sub_one]; omega
        simp [down,mask,decorate,hh,hy] at hd hm ⊢
        exact ⟨hd,hm⟩
    | succ x =>
      obtain ⟨hd,hm⟩ := ih hz (by simpa using hl)
      simp [down,mask,decorate,hd,hm] at hd hm ⊢
      exact ⟨hd,hm⟩

theorem down_len (w : Word) : (down w).length = w.length := List.length_map _

theorem stencil_head (k : ℕ) (o : Op) : (stencil k o).headD 0 = hit o := by
  cases o with
  | leaf => cases k <;> rfl
  | join i b r => cases r <;> rfl

theorem last_append (u v : Word) (x : ℕ) :
    (u ++ v).getLastD x = v.getLastD (u.getLastD x) := by
  induction u generalizing x with
  | nil => rfl
  | cons y u ih =>
    rw [List.cons_append,List.getLastD_cons,List.getLastD_cons]
    exact ih _

theorem digits_last (n x b : ℕ) : (digits (n+1) x).getLastD b = x := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [digits_next,List.getLastD_cons]
    exact ih _

theorem stencil_last (k : ℕ) (o : Op) : (stencil k o).getLastD 0 = tick o := by
  cases o with
  | leaf => cases k with
    | zero => rfl
    | succ k => exact digits_last _ _ _
  | join i b r =>
    rw [stencil,last_append,List.getLastD_cons,last_append]
    cases b with
    | zero =>
      cases i with
      | zero => rfl
      | succ i =>
        change (digits (i+1) 0).getLastD 1 = 0
        exact digits_last _ _ _
    | succ b => exact digits_last _ _ _

theorem head_of_mask (hh : down u = 0::w) : ∃ t, u = (mask u).headD 0 :: t ∧ down t = w ∧
    (mask u).headD 0 ≤ 1 := by
  cases u with
  | nil => simp [down] at hh
  | cons y u =>
    obtain ⟨hy,hu⟩ := List.cons.inj hh
    have hg : y ≤ 1 := by
      change Nat.pred y = 0 at hy
      rw [Nat.pred_eq_sub_one] at hy
      omega
    exact ⟨u,by simp [mask,hg],hu,by simp [mask,hg]⟩

end PoweredCatalan
