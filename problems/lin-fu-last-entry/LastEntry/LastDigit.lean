import LastEntry.LastSplit

/-! Promotion of the last old zero is the first event that can change
a zero last entry. Once positive, the last entry goes up at every step. -/

namespace LastEntry
open PoweredCatalan Op

def lastTick : Trace → ℕ
  | [] => 0
  | (x,o)::v => if tick o = 0 then lastTick v else max x (lastTick v)

def nextDigit (d c : ℕ) := if d = 0 then c else d+1

variable {x n : ℕ} {o : Op} {s : Trace}

theorem down_end (w : Word) :
    w.getLastD 0 = nextDigit ((down w).getLastD 0) ((mask w).getLastD 0) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d _ =>
    rw [last_append]
    change d = _
    rw [show down (w ++ [d]) = down w ++ [d.pred] by simp [down],last_append]
    change d = nextDigit d.pred _
    match d with
    | 0 => rw [show mask (w++[0]) = mask w ++ [0] by simp [mask],last_append]; rfl
    | 1 => rw [show mask (w++[1]) = mask w ++ [1] by simp [mask],last_append]; rfl
    | d+2 => simp [nextDigit]

theorem unroll_end (hs : Walk 1 s) (ho : Fits (width 1 s) o) (x : ℕ) :
    (unroll ((x,o)::s)).getLastD 0 =
      nextDigit ((unroll s).getLastD 0) (tick o) := by
  obtain ⟨hd,hm⟩ := unpack hs ho
  change (0::suffix s o).getLastD 0 = _
  rw [List.getLastD_cons,down_end,hd,hm,stencil_last]

theorem tick_small (o : Op) : tick o ≤ 1 := by
  cases o <;> simp [tick]
  split <;> decide

theorem unroll_last (hs : Walk 1 s) (ha : labels s = List.range' (x+1) n) :
    lastTick s = if (unroll s).getLastD 0 = 0 then 0 else
        x + (unroll s).getLastD 0 := by
  induction n generalizing x s with
  | zero =>
    have hh : s = [] := by simpa [labels] using ha
    subst s; rfl
  | succ n ih =>
    cases s with
    | nil => simp at ha
    | cons e s =>
      rcases e with ⟨v,o⟩
      rw [List.range'_succ,labels_cons,List.cons.injEq] at ha
      obtain ⟨rfl,he⟩ := ha
      rw [Walk] at hs
      rw [lastTick,ih hs.1 he,unroll_end hs.1 hs.2,nextDigit]
      have := tick_small o
      split_ifs <;> first | contradiction | omega

theorem close_last (hs : Walk 1 s) (ha : labels s = List.range' 2 n) :
    lastTick (close 1 s) = (unroll s).getLastD 0 + 1 := by
  rw [close,lastTick,unroll_last (x:=1) hs ha]
  have he : tick (rootStep (width 1 s)) = 1 := by simp [rootStep,tick]
  rw [he,if_neg (by decide : (1:ℕ) ≠ 0)]
  split <;> omega

end LastEntry
