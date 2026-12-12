import Singleton.Bands

/-!
# Period breaks for the 2R exchange

Reversing the original word would shift the middle label in the
opposite direction. We therefore read the 2R word directly.
-/

namespace Hughes

variable {α : Type} {T a b c : List α} {h j k l : Nat}

def rightWord (T a b c : List α) (k l : Nat) : List α :=
  a++copies T k++c++b++copies T l

structure RightBands (u v z : List α) (f : Nat → Option α) (p q H K : Nat) : Prop where
  size : z.length = u.length+v.length
  first : ∀ x, Defect f p q x → Break z p (H-p+x)
  middle : ∀ x, Defect f p q x → Break z p (H-q+K-p+x)
  last : ∀ x, Defect f p q x →
    z[u.length+K-p+x]? = f (q+x) ∧ z[u.length+K-p+x+p]? = f x
  tail : ∀ t, K ≤ t → t < v.length → z[u.length+t]? = f t

namespace Family

variable (F : Family T a b c h j k l)
include F

private theorem from_c (t : Nat) (ht : t < c.length) :
    c[t]? = stream T (b.length+t) := by
  have he := F.lengths
  rw [← copies_get (n:=j) (by omega),← F.bc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem right_bands (hb : b.length < T.length) :
    RightBands (a++b++c) (baseWord T k l) (rightWord T a b c k l) (stream T)
      T.length b.length (h*T.length) (k*T.length) := by
  have hm := (F.pattern hb).shape
  have he := F.lengths
  let d := a++copies T k
  let e := d++c++b
  have hd : d.length = a.length+k*T.length := by simp [d]
  have hu : (a++b++c).length = a.length+j*T.length := by
    simp only [List.length_append]
    omega
  have hl : e.length = (a++b++c).length+k*T.length := by
    simp only [e,List.length_append]
    omega
  have hc : ∀ t < c.length, (rightWord T a b c k l)[d.length+t]? =
      stream T (b.length+t) := by
    intro t ht
    change (d++c++b++copies T l)[d.length+t]? = _
    rw [List.append_assoc (d++c),local_get d c _ ht,F.from_c t ht]
  have ht : ∀ t < l*T.length, (rightWord T a b c k l)[e.length+t]? = stream T t := by
    intro t ht
    change (e++copies T l)[e.length+t]? = _
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,copies_get ht]
  have st : Stable (stream T) T.length := by
    intro t
    rw [Nat.add_comm,stream_period]
  have sh : Stable (stream T) (h*T.length) := stream_repeat T h
  have sj : Stable (stream T) (j*T.length) := stream_repeat T j
  have sk : Stable (stream T) (k*T.length) := stream_repeat T k
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [rightWord,baseWord,List.length_append,copies_len]
    omega
  · intro x hx
    have := (F.pattern hb).border _ hx
    have ha : a[h*T.length-T.length+x]? = stream T x := by
      have hh := F.u_left (h*T.length-T.length+x) (by omega)
      rw [List.append_assoc,List.getElem?_append_left (by omega),sh.sub st (by omega)] at hh
      exact hh
    unfold Break rightWord
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by omega),ha,
      show h*T.length-T.length+x+T.length = a.length+(b.length+x) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [copies_len]; omega),copies_get (by omega)]
    exact Ne.symm hx.2
  · intro x hx
    have := (F.pattern hb).border _ hx
    have hp : (rightWord T a b c k l)[a.length+(k*T.length-T.length+x)]? =
        stream T x := by
      unfold rightWord
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [copies_len]; omega),copies_get (by omega),
        sk.sub st (by omega)]
    unfold Break
    rw [show h*T.length-b.length+k*T.length-T.length+x+T.length = d.length+x by omega,
      hc x (by omega),show h*T.length-b.length+k*T.length-T.length+x =
        a.length+(k*T.length-T.length+x) by omega,hp]
    exact Ne.symm hx.2
  · intro x hx
    have := (F.pattern hb).border _ hx
    constructor
    · rw [show (a++b++c).length+k*T.length-T.length+x =
          d.length+(j*T.length-T.length+x) by omega,
        hc _ (by omega),show b.length+(j*T.length-T.length+x) =
          j*T.length-T.length+(b.length+x) by omega,sj.sub st (by omega)]
    · rw [show (a++b++c).length+k*T.length-T.length+x+T.length = e.length+x by omega,
        ht _ (by omega)]
  · intro t h₁ h₂
    rw [show (a++b++c).length+t = e.length+(t-k*T.length) by omega,ht _ (by omega)]
    have hh := sk (t-k*T.length)
    rw [Nat.add_sub_of_le h₁] at hh
    exact hh.symm

end Family
end Hughes
