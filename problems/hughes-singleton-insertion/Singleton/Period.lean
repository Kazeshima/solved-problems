import Singleton.Blocks

/-!
# Primitive words and aligned occurrences

The key property of a primitive word of length p is that a length-p
factor of its repetition determines the phase. We derive this directly
from the definition by proper powers.
-/

namespace Hughes
variable {α : Type}

def copies (T : List α) : Nat → List α
  | 0 => []
  | n+1 => T ++ copies T n

@[simp] theorem copies_zero (T : List α) : copies T 0 = [] := rfl
@[simp] theorem copies_one (T : List α) : copies T 1 = T := by simp [copies]

@[simp] theorem copies_len (T : List α) (n : Nat) :
    (copies T n).length = n*T.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_add (T : List α) (n m : Nat) :
    copies T (n+m) = copies T n ++ copies T m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem copies_commute (T : List α) (n m : Nat) :
    copies T n ++ copies T m = copies T m ++ copies T n := by
  rw [← copies_add,← copies_add,Nat.add_comm]

def Primitive (T : List α) : Prop :=
  0 < T.length ∧ ∀ (z : List α) (n : Nat), T = copies z n → n ≤ 1

private theorem commute_aux (bound : Nat) (x y : List α)
    (hlen : x.length+y.length ≤ bound) (hx : 0 < x.length) (hy : 0 < y.length)
    (he : x++y = y++x) :
    ∃ (T : List α) (s t : Nat), 0 < s ∧ 0 < t ∧ x = copies T s ∧ y = copies T t := by
  induction bound generalizing x y with
  | zero => omega
  | succ n ih =>
    rcases List.append_eq_append_iff.mp he with ⟨z,e,h⟩|⟨z,e,h⟩
    · by_cases hz : 0 < z.length
      · have hb := congrArg List.length e
        simp only [List.length_append] at hb
        obtain ⟨T,s,t,hs,ht,h₁,h₂⟩ := ih x z (by omega) hx hz (e.symm.trans h)
        exact ⟨T,s,s+t,hs,by omega,h₁,by rw [copies_add,← h₁,← h₂,e]⟩
      · rw [List.eq_nil_of_length_eq_zero (by omega : z.length = 0),List.append_nil] at e
        exact ⟨x,1,1,by decide,by decide,by simp,by simp [e]⟩
    · by_cases hz : 0 < z.length
      · have hb := congrArg List.length e
        simp only [List.length_append] at hb
        obtain ⟨T,s,t,hs,ht,h₁,h₂⟩ := ih y z (by omega) hy hz (e.symm.trans h)
        exact ⟨T,s+t,s,by omega,hs,by rw [copies_add,← h₁,← h₂,e],h₁⟩
      · rw [List.eq_nil_of_length_eq_zero (by omega : z.length = 0),List.append_nil] at e
        exact ⟨y,1,1,by decide,by decide,by simp [e],by simp⟩

theorem Primitive.noncommuting {T x y : List α} (ht : Primitive T)
    (he : T = x++y) (hx : 0 < x.length) (hy : 0 < y.length) : x++y ≠ y++x := by
  intro hc
  obtain ⟨z,s,t,hs,ht',h₁,h₂⟩ := commute_aux _ x y (Nat.le_refl _) hx hy hc
  have := ht.2 z (s+t) (by rw [copies_add,← h₁,← h₂,he])
  omega

def stream (T : List α) (x : Nat) : Option α := T[x%T.length]?

theorem stream_init {T : List α} {x : Nat} (h : x < T.length) :
    stream T x = T[x]? := by rw [stream,Nat.mod_eq_of_lt h]

theorem stream_repeat (T : List α) (n x : Nat) :
    stream T (n*T.length+x) = stream T x := by
  unfold stream
  rw [Nat.add_comm,Nat.add_mul_mod_self_right]

theorem stream_period (T : List α) (x : Nat) : stream T (x+T.length) = stream T x := by
  simpa only [Nat.one_mul,Nat.add_comm] using stream_repeat T 1 x

theorem copies_get {T : List α} {n i : Nat} (hi : i < n*T.length) :
    (copies T n)[i]? = stream T i := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [copies]
    by_cases h : i < T.length
    · rw [List.getElem?_append_left h,stream_init h]
    · rw [Nat.succ_mul] at hi
      rw [List.getElem?_append_right (by omega),ih (by omega)]
      exact (show stream T i = stream T (i-T.length) by
        unfold stream
        rw [Nat.mod_eq_sub_mod (by omega : i ≥ T.length)]).symm

theorem Primitive.no_shift {T : List α} (hp : Primitive T)
    (s : Nat) (hs : 0 < s) (ht : s < T.length)
    (same : ∀ t < T.length, stream T (s+t) = stream T t) : False := by
  let a := T.take s
  let b := T.drop s
  have ha : a.length = s := by simp [a,Nat.min_eq_left (Nat.le_of_lt ht)]
  have hb : b.length = T.length-s := by simp [b]
  have he : T = a++b := (List.take_append_drop _ _).symm
  apply hp.noncommuting he (by omega) (by omega)
  rw [← he]
  apply List.ext_getElem?
  intro i
  by_cases h : i < T.length
  · rw [← stream_init h,← same i h]
    by_cases hi : i < b.length
    · rw [List.getElem?_append_left hi,stream_init (by omega : s+i < T.length)]
      exact (List.getElem?_drop (xs:=T) (i:=s) (j:=i)).symm
    · rw [List.getElem?_append_right (by omega),hb]
      unfold a stream
      rw [List.getElem?_take_of_lt (by omega),Nat.mod_eq_sub_mod (by omega : s+i ≥ T.length),
        Nat.mod_eq_of_lt (by omega : s+i-T.length < T.length),
        show s+i-T.length = i-(T.length-s) by omega]
  · rw [List.getElem?_eq_none (by omega : T.length ≤ i),
      List.getElem?_eq_none (by simp only [List.length_append]; omega : (b++a).length ≤ i)]

theorem Primitive.aligned {T : List α} (hp : Primitive T)
    (s : Nat) (same : ∀ t < T.length, stream T (s+t) = stream T t) :
    s % T.length = 0 := by
  by_cases h : s % T.length = 0
  · exact h
  · exfalso
    apply hp.no_shift (s % T.length) (by omega) (Nat.mod_lt _ hp.1)
    intro t ht
    change T[(s % T.length + t) % T.length]? = _
    rw [Nat.mod_add_mod]
    exact same t ht

end Hughes
