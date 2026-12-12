import NoGap.Buffer

/-!
# Rigidity at every change of letter

Across a cut x|y with x ≠ y, every representation reaches exactly
the same position of both sources. At the ends of a constant run,
a given tag need only be found somewhere in the run.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r m n : Mask α}

private theorem side_le (hd : Apart (ins (l++r)) (base (l++r)))
    (hp : showWord l = showWord m) (hs : showWord r = showWord n)
    (hu : ins l ++ ins r = ins m ++ ins n)
    (hv : base l ++ base r = base m ++ base n)
    (hx : (showWord l.reverse).head? = some x)
    (hy : (showWord r).head? = some y) (hne : x ≠ y) :
    (ins l).length ≤ (ins m).length := by
  by_cases ht : (ins l).length ≤ (ins m).length
  · exact ht
  have hw := congrArg List.length hp
  simp at hw
  have hl := mask_size l
  have hm := mask_size m
  obtain ⟨a,hal,han⟩ := extend_right hu.symm (by omega)
  obtain ⟨b,hbm,hbr⟩ := extend_right hv (by omega)
  have he : a ≠ [] := by
    intro he
    rw [he,List.append_nil] at hal
    exact ht (Nat.le_of_eq (congrArg List.length hal))
  have hd' : Apart (ins l ++ ins r) (base l ++ base r) := by
    simpa [ins,base] using hd
  have hd₁ : Apart (ins l) (base m) := by
    rw [hv] at hd'
    exact hd'.initial
  have hd₂ : Apart (ins n) (base r) := by
    rw [hu] at hd'
    exact hd'.suffix
  rcases buffer (a:=a.reverse) (b:=b.reverse) (m:=l.reverse) (n:=m.reverse)
      (by simp [hp]) (by simp [ins] at hal ⊢; simp [hal])
      (by simp [base] at hbm ⊢; simp [hbm]) (by simpa [ins,base] using hd₁.reverse)
      with h|⟨z,k,hz,_,he₁,_⟩
  · exact False.elim (he (by simpa using h.1))
  rcases buffer hs.symm han hbr hd₂ with h|⟨t,j,ht',_,he₂,_⟩
  · exact False.elim (he h.1)
  rw [ht',run_reverse,run_succ,run_succ] at hz
  obtain ⟨rfl,_⟩ := List.cons.inj hz
  have hh := he₂.head
  rw [← hs,hy] at hh
  exact False.elim (hne (Option.some.inj (hx.symm.trans (he₁.head.trans hh.symm))))

theorem Same.split (h : Same (l++r) m) (hd : Apart (ins (l++r)) (base (l++r)))
    (hx : (showWord l.reverse).head? = some x)
    (hy : (showWord r).head? = some y) (hne : x ≠ y) :
    ∃ a b, m = a++b ∧ Same l a ∧ Same r b := by
  let a := m.take l.length
  let b := m.drop l.length
  have he : m = a++b := (List.take_append_drop _ _).symm
  have hw : showWord l ++ showWord r = showWord a ++ showWord b := by
    rw [← word_append,h.word,← word_append,← he]
  have hu : ins l ++ ins r = ins a ++ ins b := by
    simpa [ins,he] using h.left
  have hv : base l ++ base r = base a ++ base b := by
    simpa [base,he] using h.right
  have hlen : (showWord l).length = (showWord a).length := by
    have hh := congrArg List.length h.word
    simp at hh
    simp [a]
    omega
  have hp := List.append_inj_left hw hlen
  have hs := List.append_inj_right hw hlen
  have hda : Apart (ins (a++b)) (base (a++b)) := by
    rw [← he,← h.left,← h.right]
    exact hd
  have hx' : (showWord a.reverse).head? = some x := by
    simpa [hp] using hx
  have h₁ := side_le hd hp hs hu hv hx hy hne
  have h₂ := side_le hda hp.symm hs.symm hu.symm hv.symm hx' (by rw [← hs,hy]) hne
  have hl := Nat.le_antisymm h₁ h₂
  have hr : (base l).length = (base a).length := by
    have := mask_size l
    have := mask_size a
    simp at hlen
    omega
  exact ⟨a,b,he,⟨hp,List.append_inj_left hu hl,List.append_inj_left hv hr⟩,
    ⟨hs,List.append_inj_right hu hl,List.append_inj_right hv hr⟩⟩

private theorem leading_both (h : Same ((true,x)::l) ((false,x)::r))
    (hd : Apart (ins ((true,x)::l)) (base ((true,x)::l))) :
    Early true x ((false,x)::r) ∧ Early false x ((true,x)::l) := by
  have hd' : Apart (ins r) (base l) := by
    rw [h.left] at hd
    exact hd
  rcases buffer (m:=r) (n:=l) (a:=[x]) (b:=[x]) (List.cons.inj h.word).2.symm
    h.left.symm h.right hd' with h|⟨z,k,hz,_,he₁,he₂⟩
  · simp at h
  rw [run_succ] at hz
  obtain ⟨rfl,_⟩ := List.cons.inj hz
  exact ⟨he₁.delay,he₂.delay⟩

theorem Same.early (h : Same ((b,x)::l) m)
    (hd : Apart (ins ((b,x)::l)) (base ((b,x)::l))) : Early b x m := by
  cases m with
  | nil => have := h.word; simp at this
  | cons g m =>
    obtain ⟨j,y⟩ := g
    obtain rfl : x = y := (List.cons.inj h.word).1
    cases b <;> cases j
    · exact early_now _ _ _
    · rw [h.left,h.right] at hd
      exact (leading_both h.symm hd).2
    · exact (leading_both h hd).1
    · exact early_now _ _ _

end Hughes.Gap
