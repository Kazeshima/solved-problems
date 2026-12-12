import Transition.Tight

/-!
# Pinning both projections by the output cut

If each expansion has no additions at its inner end, every mask
passes through precisely the same pair of source positions there.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

theorem mask_split (h : showWord m = S++T) :
    ∃ a b : Mask α, m=a++b ∧ showWord a=S ∧ showWord b=T := by
  induction S generalizing m with
  | nil => exact ⟨[],m,rfl,rfl,h⟩
  | cons z S ih =>
    cases m with
    | nil => simp at h
    | cons g m =>
      obtain ⟨c,t⟩ := g
      change t::showWord m = z::(S++T) at h
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      obtain ⟨a,b,rfl,rfl,rfl⟩ := ih h'
      exact ⟨(c,t)::a,b,rfl,rfl,rfl⟩

private theorem matching (h : A++B=C++D) (he : A.length=C.length) :
    A=C ∧ B=D := by
  have hc : A=C := by
    simpa [he] using congrArg (List.take A.length) h
  subst C
  exact ⟨rfl,List.append_cancel_left h⟩

private theorem no_shortcut (h : Tight x L S p d) (hu : A++B=run x p++D)
    (hv : V++W=L++R) (hs : Weave A V S) : p ≤ A.length := by
  by_cases ht : p ≤ A.length
  · exact ht
  have ha : A = run x A.length := by
    have hh := congrArg (List.take A.length) hu
    rw [List.take_left,show p=A.length+(p-A.length) by omega,run_add,List.append_assoc,
      List.take_append_of_le_length (by simp)] at hh
    simpa [run] using hh
  have hw : Weave (run x A.length) V S := by rw [← ha]; exact hs
  have := h.cap hw hv.symm
  omega

theorem pin (h : Tight x L S p d) (h' : Tight y R T q e)
    (hu : A++B = run x p++run y q) (hv : V++W=L++R.reverse)
    (hs : Weave A V S) (ht : Weave B W T.reverse) :
    A=run x p ∧ B=run y q ∧ V=L ∧ W=R.reverse := by
  have hh := no_shortcut h hu hv hs
  have hi := no_shortcut h' (A:=B.reverse) (B:=A.reverse) (D:=run x p)
    (by simpa using congrArg List.reverse hu) (V:=W.reverse) (W:=V.reverse) (R:=L.reverse)
    (by simpa using congrArg List.reverse hv) (by simpa using ht.reverse)
  have hj := congrArg List.length hu
  have hk := hs.length
  have hl := h.expansion.length
  simp at hi hj
  exact ⟨(matching hu (by simp; omega)).1,(matching hu (by simp; omega)).2,
    matching hv (by omega)⟩

theorem starts_mono (m : Mask α) : starts true m ≤ starts false m ∧
    starts false m ≤ starts true m+1 := by
  cases m with
  | nil => simp [starts]
  | cons g m =>
    obtain ⟨c,z⟩ := g
    cases c <;> simp [starts,toll] <;> omega

theorem starts_add (m r : Mask α) (c : Bool) :
    starts c m + starts true r ≤ starts c (m++r) ∧
    starts c (m++r) ≤ starts c m + starts false r := by
  induction m generalizing c with
  | nil =>
    have := starts_mono r
    cases c <;> simp [starts] <;> omega
  | cons g m ih =>
    obtain ⟨b,z⟩ := g
    have := ih b
    simp [starts]
    omega

theorem starts_flip (m : Mask α) (x : α) : starts false m.reverse = starts false m := by
  have h := starts_rev false x m
  rw [starts_cut] at h
  simpa [starts,toll] using h

theorem Tight.pay (h : Tight x V S p d) (hi : ins m=run x p) (hv : base m=V)
    (hs : showWord m=S) : d ≤ starts true m.reverse := by
  have hh := h.expansion.lower (n:=[(true,x)]) hs hv
    (fun z hz => run_mem (hi ▸ hz)) (by simp [ins])
  have he := starts_rev true x m.reverse
  rw [List.reverse_reverse] at he
  rw [he] at hh
  simp [toll] at hh
  exact hh

end Hughes.Gap.Transition
