import Shared.Minimum
import Shared.Exchange

/-!
Interpolation across an adjacent transposition. A move of a whole
subblock can be implemented by repeated adjacent transpositions
in the same direction. The two involved runs need not be maximal.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {c : Bool}

def Block (c : Bool) (m n : Mask α) :=
  ∃ l r u v, m = l++(ink (!c) v++ink c u)++r ∧ n = l++(ink c u++ink (!c) v)++r ∧
    u ≠ [] ∧ v ≠ []

def Bridge (a b c : Bool) (m n : Mask α) :=
  minWalk a b n ≤ minWalk a b m + 2 ∨
    (minWalk a b n = minWalk a b m + 4 ∧
      ∃ q, Block c n q ∧ minWalk a b q = minWalk a b m + 2)

theorem Block.rev (h : Block c m n) : Block (!c) m.reverse n.reverse := by
  obtain ⟨l,r,u,v,rfl,rfl,hu,hv⟩ := h
  exact ⟨r.reverse,l.reverse,v.reverse,u.reverse,by simp,by simp,by simpa,by simpa⟩

theorem Block.flip (h : Block c m n) : Block (!c) (flip m) (flip n) := by
  obtain ⟨l,r,u,v,rfl,rfl,hu,hv⟩ := h
  exact ⟨Shared.flip l,Shared.flip r,u,v,by simp,by simp,hu,hv⟩

theorem same_flip (h : Same m n) : Same (flip m) (flip n) := by
  constructor
  · simpa using h.word
  · simpa [ins,base] using h.right
  · simpa [ins,base] using h.left

theorem Neat.flip (h : Neat m) : Neat (flip m) := by
  simpa [Neat,ins,base] using Protected.symm h

theorem Optimal.flip (h : Optimal a b m) : Optimal (!a) (!b) (flip m) := by
  intro n hn
  have hh := h (Shared.flip n) (by simpa using same_flip hn)
  simpa using hh

@[simp] theorem min_rev (a b : Bool) (m : Mask α) :
    minWalk a b m.reverse = minWalk b a m := by
  obtain ⟨p,hp,k,he⟩ := realizes b a m
  rw [min_eq hp.reverse k.rev,he,walk_rev]

@[simp] theorem min_flip (a b : Bool) (m : Mask α) :
    minWalk a b (flip m) = minWalk (!a) (!b) m := by
  obtain ⟨p,hp,k,he⟩ := realizes (!a) (!b) m
  have hk : Optimal a b (flip p) := by simpa using k.flip
  rw [min_eq (same_flip hp) hk,he,walk_flip]

theorem Bridge.rev (h : Bridge a b c m n) :
    Bridge b a (!c) m.reverse n.reverse := by
  rcases h with h|⟨he,q,hq,hw⟩
  · left; simpa
  · exact Or.inr ⟨by simpa,_,hq.rev,by simpa⟩

theorem Bridge.flip (h : Bridge a b c m n) :
    Bridge (!a) (!b) (!c) (flip m) (flip n) := by
  rcases h with h|⟨he,q,hq,hw⟩
  · left; simpa
  · exact Or.inr ⟨by simpa,_,hq.flip,by simpa⟩

theorem walk_drop (a b c : Bool) (x : α) (l r : Mask α) :
    walk a (l++r) b ≤ walk a (l++(c,x)::r) b := by
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append,walk_cons]
    by_cases hc : a = c
    · simp [hc]
    have := walk_start a b c r
    simp [ch,hc]
    omega
  | cons z l ih =>
    obtain ⟨e,y⟩ := z
    simp [ih e]

theorem walk_add_pair (a b c : Bool) (x y : α) (l r : Mask α) :
    walk a (l++(c,x)::(!c,y)::r) b ≤ walk a (l++r) b + 2 := by
  rw [walk_app,walk_app,walk_cons,walk_cons,ch_not]
  have hw := walk_start (!c) b (tl a l) r
  by_cases he : tl a l = c
  · rw [he] at hw
    rw [he,ch_rfl]
    omega
  · have hh : tl a l = !c := by cases c <;> simp_all
    rw [hh,ch_not']
    omega

theorem walk_swap_pair (a b c : Bool) (x y : α) (l r : Mask α) :
    walk a (l++(!c,y)::(c,x)::r) b ≤ walk a (l++(c,x)::(!c,y)::r) b + 2 := by
  have := pair_walk (u:=[y]) (v:=[x]) (by simp) (by simp) l r a (!c) b
  simpa using this

theorem sharp_pair (h : walk a (l++(true,y)::(false,x)::r) b =
      walk a (l++(false,x)::(true,y)::r) b + 2) :
    tl a l = false ∧ hd r b = true := by
  have ht : walk a (l++[(true,y),(false,x)]++r) b =
      walk a (l++[(false,x),(true,y)]++r) b + 2 := by simpa using h
  rw [walk_mid,walk_mid] at ht
  generalize tl a l = i at *
  generalize hd r b = j at *
  cases i <;> cases j <;> simp [ch] at * <;> omega

end Hughes.Gap.Shared
