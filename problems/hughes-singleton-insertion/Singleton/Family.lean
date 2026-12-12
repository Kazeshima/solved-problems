import Singleton.Period

/-!
# The common primitive word hypothesis

This is a factorisation of a three-run mask u = abc, v = LPQR,
with P = T^k, Q = T^l. The outer contexts are kept as free variables.
-/

namespace Hughes

variable {α : Type} {T a b c : List α} {h j k l : Nat}

def baseWord (T : List α) (k l : Nat) : List α :=
  copies T k ++ copies T l

def core (T a b c : List α) (k l : Nat) : List α :=
  a ++ copies T k ++ b ++ copies T l ++ c

def exchanged (T d b c : List α) (h l : Nat) : List α :=
  d ++ copies T h ++ b ++ copies T l ++ c

structure Family (T a b c : List α) (h j k l : Nat) : Prop where
  prim : Primitive T
  pos : 0 < a.length ∧ 0 < b.length ∧ 0 < c.length ∧ 0 < k ∧ 0 < l
  ab : a++b = copies T h
  bc : b++c = copies T j

def Criterion (T b : List α) (h j k l : Nat) : Prop :=
  b.length < T.length ∧ h < k ∧ j ≤ k ∧ j < l ∧ h ≤ l

theorem copies_left {n : Nat} (T : List α) (hn : 0 < n) :
    copies T n = T ++ copies T (n-1) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem copies_right {n : Nat} (T : List α) (hn : 0 < n) :
    copies T n = copies T (n-1) ++ T := by
  rw [← show copies T (n-1) ++ copies T 1 = copies T n by
    rw [← copies_add,show n-1+1 = n by omega],copies_one]

namespace Family
variable (F : Family T a b c h j k l)
include F

theorem lengths : a.length+b.length = h*T.length ∧ b.length+c.length = j*T.length := by
  have ha := congrArg List.length F.ab
  have hc := congrArg List.length F.bc
  simp only [List.length_append,copies_len] at ha hc
  exact ⟨ha,hc⟩

theorem positive : 0 < h ∧ 0 < j := by
  have hp := F.pos
  have he := F.lengths
  constructor
  · cases h with
    | zero => simp only [Nat.zero_mul] at he; omega
    | succ => omega
  · cases j with
    | zero => simp only [Nat.zero_mul] at he; omega
    | succ => omega

theorem overlap (hb : b.length < T.length) :
    ∃ A C, T = A++b ∧ T = b++C ∧
      a = copies T (h-1) ++ A ∧ c = C ++ copies T (j-1) := by
  obtain ⟨hh,hj⟩ := F.positive
  have e := F.ab.trans (copies_right T hh)
  have e' := F.bc.trans (copies_left T hj)
  rcases List.append_eq_append_iff.mp e with ⟨x,_,hx⟩|⟨A,ha,hA⟩
  · have := congrArg List.length hx
    rw [List.length_append] at this
    omega
  rcases List.append_eq_append_iff.mp e' with ⟨C,hC,hc⟩|⟨x,hx,_⟩
  · exact ⟨A,C,hA,hC,ha,hc⟩
  · have := congrArg List.length hx
    rw [List.length_append] at this
    omega

theorem prefix_letter (t : Nat) (ht : t < b.length) : b[t]? = stream T t := by
  have he := F.lengths
  rw [← show (b++c)[t]? = b[t]? from List.getElem?_append_left ht,F.bc,copies_get (by omega)]

theorem suffix_letter (t : Nat) (ht : t < b.length) :
    stream T (a.length+t) = stream T t := by
  have he := F.lengths
  rw [← copies_get (n:=h) (by omega),← F.ab,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,F.prefix_letter t ht]

theorem long_overlap (hb : T.length ≤ b.length) : ∃ n, a = copies T n := by
  have hp := F.prim.1
  have ha := F.prim.aligned a.length (fun t ht => F.suffix_letter t (by omega))
  let n := a.length/T.length
  have hn : n*T.length = a.length := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
  have hd : n ≤ h := by
    apply Classical.byContradiction
    intro ht
    have := Nat.mul_lt_mul_of_pos_right (show h < n by omega) hp
    have he := F.lengths
    omega
  have he : a++b = copies T n ++ copies T (h-n) := by
    rw [F.ab,← copies_add,show n+(h-n) = h by omega]
  exact ⟨n,List.append_inj_left he (by rw [copies_len,hn])⟩

omit F in
theorem three_run (T a b c L R : List α) (k l : Nat) :
    Insert 3 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  simpa only [baseWord,core,List.append_assoc] using
    three L (copies T k) (copies T l) R a b c

end Family
end Hughes
