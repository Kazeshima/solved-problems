import StateMaximum.Cursor
import StateMaximum.RandomBlock
import StateMaximum.Reader

/-!
Run the public cursor on a permutation supply. A first kind of key
is a proposer. A second kind supplies the artificial extension after
overflow or completion, using a distinct permutation at each time.
-/

open Finset StableMatching StableMatching.Market StateMaximum.Allocation
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock

abbrev Key (n T : ℕ) := Agent n ⊕ Fin (T+1)
abbrev Cases (n h T : ℕ) := Supply (Key n T) (Fin h)

variable {n h b T : ℕ}

def rows (x : Cases n h T) : Rows n h := fun p => x (.inl p)
def base (x : Cases n h T) := lists (rows x)

def Enabled (h b : ℕ) (C : Cursor n) :=
  (C.log.image Prod.snd).card < h ∧ b + pointers C.log C.row < h

structure Plan (n h b T : ℕ) where
  hn : h ≤ n
  hh : 0 < h
  team : Finset (Agent n)
  size : team.card = h
  first : Agent n
  member : first ∈ team

namespace Plan
variable (A : Plan n h b T)

def machine : Reader (Key n T) (Fin h) (Cursor n) where
  start := Cursor.initial A.first
  request t C :=
    if he : Enabled h b C then
      (.inl C.row,⟨b + pointers C.log C.row,he.2⟩)
    else
      (.inr ⟨min t T,Nat.lt_succ_of_le (min_le_right _ _)⟩,⟨0,A.hh⟩)
  advance _ C r := if Enabled h b C then C.advance A.team (site A.hn r) else C

abbrev step (x : Cases n h T) (t : ℕ) := A.machine.state x t
abbrev log (x : Cases n h T) (t : ℕ) := (A.step x t).log
abbrev row (x : Cases n h T) (t : ℕ) := (A.step x t).row
abbrev draw (x : Cases n h T) (t : ℕ) := A.machine.answer x t

variable (x : Cases n h T) {t s : ℕ}

theorem active_query (he : Enabled h b (A.step x t)) :
    A.machine.query x t = (.inl (A.row x t),⟨b + pointers (A.log x t) (A.row x t),he.2⟩) :=
  dif_pos he

theorem extra_key (he : ¬ Enabled h b (A.step x t)) :
    (A.machine.query x t).1 = .inr ⟨min t T,Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  change (if ha : Enabled h b (A.step x t) then
    ((Sum.inl (A.row x t) : Key n T),(⟨b+pointers (A.log x t) (A.row x t),ha.2⟩ : Fin h))
    else (.inr ⟨min t T,Nat.lt_succ_of_le (min_le_right _ _)⟩,⟨0,A.hh⟩)).1 = _
  rw [dif_neg he]

theorem next (t : ℕ) :
    A.step x (t+1) = if Enabled h b (A.step x t) then
      (A.step x t).advance A.team (site A.hn (A.draw x t)) else A.step x t := rfl

theorem log_next (he : Enabled h b (A.step x t)) :
    A.log x (t+1) = insert (A.row x t,site A.hn (A.draw x t)) (A.log x t) := by
  unfold log
  rw [A.next,if_pos he]
  rfl

theorem log_mono (hst : s ≤ t) : A.log x s ⊆ A.log x t := by
  induction hst with
  | refl => exact Subset.refl _
  | @step t _ ih =>
    by_cases he : Enabled h b (A.step x t)
    · rw [A.log_next x he]
      exact ih.trans (subset_insert _ _)
    · unfold log
      rw [A.next,if_neg he]
      exact ih

theorem sampled_target (he : Enabled h b (A.step x t)) :
    site A.hn (A.draw x t) =
      (base x).target (b + pointers (A.log x t) (A.row x t)) (A.row x t) := by
  unfold draw Reader.answer
  rw [A.active_query x he]
  exact (site_target A.hn (rows x) _ ⟨_,he.2⟩).symm

theorem runs {C : Cursor n} (hc : C.valid A.team (block A.hn) (base x) b)
    (he : Enabled h b C) : (base x).Running b A.team (block A.hn) C.log C.row := by
  rcases hc.2 with hm | hm
  · exact hm
  · have hs := he.1
    rw [hm.touched,block_card] at hs
    omega

theorem progress (he : Enabled h b (A.step x t))
    (hc : (A.step x t).valid A.team (block A.hn) (base x) b) :
    (A.step x (t+1)).correct (base x) b ∧
      ((base x).Filled b A.team (block A.hn) (A.log x (t+1)) ∨
      ((base x).Running b A.team (block A.hn) (A.log x (t+1)) (A.row x (t+1)) ∧
        pointers (A.log x (t+1)) (A.row x (t+1)) =
          min (pointers (A.log x t) (A.row x t)+1)
            ((base x).load b (A.log x t) (site A.hn (A.draw x t))))) := by
  have hn := A.runs x hc he
  unfold log row
  rw [A.next,if_pos he,A.sampled_target x he]
  exact Cursor.progress hc.1 hn (initial A.hn (rows x))
    (A.size.trans (block_card A.hn).symm) (by rw [block_card]; exact he.2)

theorem valid (t : ℕ) : (A.step x t).valid A.team (block A.hn) (base x) b := by
  induction t with
  | zero => exact Cursor.start A.member
  | succ t ih =>
    by_cases he : Enabled h b (A.step x t)
    · obtain ⟨hc,hf | ⟨hr,_⟩⟩ := A.progress x he ih
      · exact ⟨hc,.inr hf⟩
      · exact ⟨hc,.inl hr⟩
    · rw [A.next,if_neg he]
      exact ih

end Plan
end StateMaximum.RandomBlock
