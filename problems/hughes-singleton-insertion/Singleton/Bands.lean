import Singleton.Exclude
import Singleton.Family

/-!
# Reading the phase bands from the factorisation
-/

namespace Hughes.Family

variable {α : Type} {T a b c : List α} {h j k l : Nat}

private theorem length_gap {x y : Nat} (p : Nat) (he : x < y) :
    x*p+p ≤ y*p := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right p (show x+1 ≤ y from he)

private theorem length_cases {x y : Nat} (p : Nat) (he : x ≤ y) :
    y*p = x*p ∨ x*p+p ≤ y*p := by
  by_cases h : x = y
  · exact Or.inl (by rw [h])
  · exact Or.inr (length_gap _ (by omega))

theorem base_letter (T : List α) (k l t : Nat) (ht : t < (baseWord T k l).length) :
    (baseWord T k l)[t]? = stream T t := by
  rw [baseWord,← copies_add,copies_len] at ht
  rw [baseWord,← copies_add,copies_get ht]

private theorem at_copy (T l r : List α) (n i : Nat)
    (hi : l.length ≤ i) (hj : i < l.length+n*T.length) :
    (l++copies T n++r)[i]? = stream T (i-l.length) := by
  rw [List.append_assoc,List.getElem?_append_right hi,
    List.getElem?_append_left (by rw [copies_len]; omega),copies_get (by omega)]

variable (F : Family T a b c h j k l)
include F

theorem u_left (t : Nat) (ht : t < h*T.length) :
    (a++b++c)[t]? = stream T t := by
  rw [F.ab,List.getElem?_append_left (by rw [copies_len]; omega),copies_get ht]

theorem u_right (t : Nat) (ht : t < j*T.length) :
    (a++b++c)[h*T.length-b.length+t]? = stream T t := by
  have he := F.lengths
  rw [List.append_assoc,F.bc,List.getElem?_append_right (by omega),
    show h*T.length-b.length+t-a.length = t by omega,copies_get ht]

theorem phase_one (hk : b.length ≤ k*T.length) (t : Nat) (ht : t < h*T.length) :
    (core T a b c k l)[t]? = stream T t := by
  have he := F.lengths
  by_cases ha : t < a.length
  · rw [← F.u_left t ht,core]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left ha,List.getElem?_append_left ha]
  · have hh := F.suffix_letter (t-a.length) (by omega)
    rw [Nat.add_sub_of_le (by omega : a.length ≤ t)] at hh
    unfold core
    rw [List.append_assoc (a++copies T k++b),List.append_assoc (a++copies T k),
      at_copy T a _ k t (by omega) (by omega),hh]

theorem phase_two (t : Nat) (ht : h*T.length ≤ t)
    (hu : t < h*T.length+k*T.length) :
    (core T a b c k l)[t]? = stream T (b.length+t) := by
  have he := F.lengths
  by_cases ha : t < a.length+k*T.length
  · unfold core
    rw [List.append_assoc (a++copies T k++b),List.append_assoc (a++copies T k),
      at_copy T a _ k t (by omega) ha,show b.length+t = h*T.length+(t-a.length) by omega,
      stream_repeat]
  · let d := a++copies T k
    have hd : d.length = a.length+k*T.length := by simp [d]
    change (d++b++copies T l++c)[t]? = _
    rw [List.append_assoc (d++b),List.append_assoc d,List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega),F.prefix_letter _ (by omega),
      show b.length+t = h*T.length+(k*T.length+(t-d.length)) by omega,
      stream_repeat,stream_repeat]

theorem phase_three (t : Nat) (ht : h*T.length+k*T.length ≤ t)
    (hu : t < h*T.length+k*T.length+l*T.length) :
    (core T a b c k l)[t]? = stream T t := by
  let d := a++copies T k++b
  have hd : d.length = h*T.length+k*T.length := by
    have := F.lengths
    simp only [d,List.length_append,copies_len]
    omega
  change (d++copies T l++c)[t]? = _
  rw [at_copy T d _ l t (by omega) (by omega)]
  have he : stream T (h*T.length+(k*T.length+(t-d.length))) =
      stream T (t-d.length) := by rw [stream_repeat,stream_repeat]
  rw [show h*T.length+(k*T.length+(t-d.length)) = t by omega] at he
  exact he.symm

theorem phase_four (t : Nat) (ht : h*T.length+k*T.length+l*T.length ≤ t)
    (hu : t < (a++b++c).length+(baseWord T k l).length) :
    (core T a b c k l)[t]? = stream T (b.length+t) := by
  let d := a++copies T k++b++copies T l
  have he := F.lengths
  have hd : d.length = h*T.length+k*T.length+l*T.length := by
    simp only [d,List.length_append,copies_len]
    omega
  simp only [baseWord,List.length_append,copies_len] at hu
  have hc : (b++c)[b.length+(t-d.length)]? = stream T (b.length+(t-d.length)) := by
    rw [F.bc,copies_get (by omega)]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hc
  change (d++c)[t]? = _
  rw [List.getElem?_append_right (by omega),hc,
    show b.length+t = h*T.length+(k*T.length+(l*T.length+(b.length+(t-d.length)))) by omega,
    stream_repeat,stream_repeat,stream_repeat]

theorem border_defect (x : Nat) (hx : Defect (stream T) T.length b.length x) :
    b.length+x < T.length := by
  have hp := Nat.le_mul_of_pos_left T.length F.positive.1
  have he := F.lengths
  have ht := hx.1
  apply Classical.byContradiction
  intro hn
  let t := b.length+x-T.length
  have hu : t = b.length+x-T.length := rfl
  have h' := F.suffix_letter t (by omega)
  have st : Stable (stream T) (h*T.length) := stream_repeat T h
  have sp : Stable (stream T) T.length := by
    intro i
    rw [Nat.add_comm,stream_period]
  rw [show a.length+t = h*T.length-T.length+x by omega,st.sub sp hp] at h'
  apply hx.2
  rw [show b.length+x = T.length+t by omega,sp,h']

omit F in
theorem gaps (hc : Criterion T b h j k l) :
    Pattern.Gaps T.length (h*T.length) (j*T.length) (k*T.length) (l*T.length) := by
  obtain ⟨_,hk,hj,hl,hh⟩ := hc
  exact ⟨⟨length_gap _ hk,length_gap _ hl,Nat.mul_le_mul_right _ hj,Nat.mul_le_mul_right _ hh⟩,
    length_cases _ hj,length_cases _ hh⟩

theorem pattern (hb : b.length < T.length) :
    Pattern (a++b++c) (baseWord T k l) (core T a b c k l) (stream T)
      T.length b.length (h*T.length) (j*T.length) (k*T.length) (l*T.length) := by
  have ha := Nat.le_mul_of_pos_left T.length F.positive.1
  have hd := Nat.le_mul_of_pos_left T.length F.positive.2
  have hg := Nat.le_mul_of_pos_left T.length F.pos.2.2.2.1
  have he := Nat.le_mul_of_pos_left T.length F.pos.2.2.2.2
  refine ⟨?_,?_,stream_repeat _ h,stream_repeat _ j,
    stream_repeat _ k,stream_repeat _ l,F.prim.no_shift,F.border_defect,
    base_letter T k l,F.u_left,F.u_right,F.phase_one (by omega),
    F.phase_two,F.phase_three,F.phase_four⟩
  · have := F.lengths
    refine ⟨F.prim.1,F.pos.2.1,hb,ha,hd,hg,he,by simp [baseWord],?_⟩
    simp only [List.length_append]
    omega
  · intro t
    rw [Nat.add_comm,stream_period]

end Hughes.Family
