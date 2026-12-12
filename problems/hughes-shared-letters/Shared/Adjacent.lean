import Shared.Canonical

/-!
All orientations of the adjacent interpolation theorem.
Reversal and tag complementation both preserve the statement
when the two external tags are transformed as well.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {p q : Mask α} {c d : Bool}

theorem bridge_zero (hxy : x ≠ y)
    (hc : Neat (l++(c,x)::(!c,y)::r))
    (hs : Same (l++(c,x)::(!c,y)::r) (p++(false,x)::(false,y)::q))
    (ho : Optimal a b (p++(false,x)::(false,y)::q)) (hlen : l.length = p.length) :
    Bridge a b c (l++(c,x)::(!c,y)::r) (l++(!c,y)::(c,x)::r) := by
  cases c
  · exact canonical hxy hc hs ho hlen
  · have hn : r.reverse.length = q.reverse.length := by
      have := same_size hs
      simp only [List.length_append,List.length_cons] at this
      simp only [List.length_reverse]
      omega
    have hc' : Neat (r.reverse++(false,y)::(true,x)::l.reverse) := by simpa using hc.rev
    have hs' : Same (r.reverse++(false,y)::(true,x)::l.reverse)
        (q.reverse++(false,y)::(false,x)::p.reverse) := by simpa using hs.reverse
    have ho' : Optimal b a (q.reverse++(false,y)::(false,x)::p.reverse) := by simpa using ho.rev
    simpa using (canonical (Ne.symm hxy) hc' hs' ho' hn).rev

theorem bridge_both (hxy : x ≠ y)
    (hc : Neat (l++(c,x)::(!c,y)::r))
    (hs : Same (l++(c,x)::(!c,y)::r) (p++(d,x)::(d,y)::q))
    (ho : Optimal a b (p++(d,x)::(d,y)::q)) (hlen : l.length = p.length) :
    Bridge a b c (l++(c,x)::(!c,y)::r) (l++(!c,y)::(c,x)::r) := by
  cases d
  · exact bridge_zero hxy hc hs ho hlen
  · have hn : (flip l).length = (flip p).length := by simpa [flip]
    have hc' : Neat (flip l++(!c,x)::(!(!c),y)::flip r) := by simpa using hc.flip
    have hs' : Same (flip l++(!c,x)::(!(!c),y)::flip r)
        (flip p++(false,x)::(false,y)::flip q) := by simpa using same_flip hs
    have ho' : Optimal (!a) (!b) (flip p++(false,x)::(false,y)::flip q) := by simpa using ho.flip
    simpa using (bridge_zero hxy hc' hs' ho' hn).flip

theorem bridge_diff
    (hs : Same (l++(c,x)::(!c,y)::r) (p++(d,x)::(!d,y)::q))
    (ho : Optimal a b (p++(d,x)::(!d,y)::q))
    (hp : showWord p = showWord l) (hq : showWord q = showWord r) :
    Bridge a b c (l++(c,x)::(!c,y)::r) (l++(!c,y)::(c,x)::r) := by
  have hh : Same (l++(!c,y)::(c,x)::r) (p++(!d,y)::(d,x)::q) := by
    rcases hs with ⟨h₁,h₂,h₃⟩
    constructor
    · simp [hp,hq]
    · cases c <;> cases d <;> simpa [ins] using h₂
    · cases c <;> cases d <;> simpa [base] using h₃
  left
  rw [min_eq hs ho]
  exact Nat.le_trans (min_le hh _ _) (walk_swap_pair _ _ _ _ _ _ _)

theorem adjacent_bridge (a b : Bool) (hc : Neat (l++(c,x)::(!c,y)::r)) :
    Bridge a b c (l++(c,x)::(!c,y)::r) (l++(!c,y)::(c,x)::r) := by
  by_cases he : x = y
  · subst y
    have hs : Same (l++(c,x)::(!c,x)::r) (l++(!c,x)::(c,x)::r) := by
      constructor <;> cases c <;> simp [ins,base]
    left
    rw [min_same hs]
    omega
  obtain ⟨m,hs,ho,_⟩ := realizes a b (l++(c,x)::(!c,y)::r)
  obtain ⟨p,q,rfl,hp,hq⟩ := split_mask (hs.word.symm.trans (word_append _ _))
  have hl : l.length = p.length := by simpa using congrArg List.length hp.symm
  cases q with
  | nil => simp at hq
  | cons z q =>
    obtain ⟨d,x'⟩ := z
    obtain ⟨rfl,hq'⟩ := List.cons.inj hq
    cases q with
    | nil => simp at hq'
    | cons t q =>
      obtain ⟨e,y'⟩ := t
      obtain ⟨rfl,hq''⟩ := List.cons.inj hq'
      rcases bool_cases e d with h|h <;> subst e
      · exact bridge_both he hc hs ho hl
      · exact bridge_diff hs ho hp hq''

end Hughes.Gap.Shared
