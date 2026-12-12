import Singleton.RightProof
import Singleton.Repair

/-!
# Exact exchange-degree vectors

The four fields use the order 1L, 1R, 2L, 2R of Ma, Zhang and Hughes.
The words displayed are before minimising over all representations.
-/

namespace Hughes

variable {α : Type} {T a b c d : List α} {h j k l : Nat}

structure FourDegrees (L a P b Q c R : List α) (s t x y : Nat) : Prop where
  first_left : Exact s (a++b++c) (L++(P++Q)++R) (L++(P++(a++b)++Q++c)++R)
  first_right : Exact t (a++b++c) (L++(P++Q)++R) (L++(a++b++P++Q++c)++R)
  second_left : Exact x (a++b++c) (L++(P++Q)++R) (L++(a++P++Q++(b++c))++R)
  second_right : Exact y (a++b++c) (L++(P++Q)++R) (L++(a++P++(b++c)++Q)++R)

theorem exact_one {u v w : List α} (h : Insert 1 u v w) : Exact 1 u v w :=
  ⟨by decide,h,fun _ hj _ => hj⟩

namespace Family
variable (F : Family T a b c h j k l)
include F

theorem original_vector (L R : List α) :
    FourDegrees L a (copies T k) b (copies T l) c R 1 1 1 1 := by
  have x := exact_one (one (L++(copies T k++copies T l)) R (a++b++c))
  have y := exact_one (one L (copies T k++copies T l++R) (a++b++c))
  have e : k+(h+l) = k+(l+h) := by omega
  have e' : h+(k+l) = k+(l+h) := by omega
  have e₁ : k+(l+j) = j+(k+l) := by omega
  have e₂ : k+(j+l) = j+(k+l) := by omega
  constructor
  · simpa only [F.ab,List.append_assoc,powers_link,Nat.add_assoc,e] using x
  · simpa only [F.ab,List.append_assoc,powers_link,Nat.add_assoc,e'] using x
  · simpa only [List.append_assoc,link F.bc,F.bc,powers_link,Nat.add_assoc,e₁] using y
  · simpa only [List.append_assoc,link F.bc,F.bc,powers_link,Nat.add_assoc,e₂] using y

theorem exchange_2R (L R : List α) (hb : b.length < T.length) :
    Exact (if h = k then 1 else 2) (a++b++c) (L++baseWord T k l++R)
      (L++rightWord T a b c k l++R) := by
  by_cases he : h = k
  · rw [if_pos he]
    have ha := F.ab.trans (congrArg (copies T) he)
    have hv : L++baseWord T k l++R = (L++a)++(b++copies T l++R) := by
      unfold baseWord
      rw [← ha]
      simp only [List.append_assoc]
    have hw : rightWord T a b c k l = a++(a++b++c)++(b++copies T l) := by
      unfold rightWord
      rw [← ha]
      simp only [List.append_assoc]
    rw [hv,hw]
    apply exact_one
    simpa only [List.append_assoc] using one (L++a) (b++copies T l++R) (a++b++c)
  · rw [if_neg he]
    apply exact_two
    · obtain ⟨d,_,hd⟩ := F.separator hb
      apply two_of L d (b++copies T l++R) a (b++c)
      · rw [List.append_assoc]
      · simp only [baseWord,hd,List.append_assoc]
      · simp only [rightWord,hd,List.append_assoc]
    · apply (F.pattern hb).right_no_one (F.right_bands hb) L R
      rcases Nat.lt_or_gt_of_ne he with hlt|hgt
      · exact Or.inl (by simpa only [Nat.succ_mul] using
          Nat.mul_le_mul_right T.length (show h+1 ≤ k from hlt))
      · exact Or.inr (by simpa only [Nat.succ_mul] using
          Nat.mul_le_mul_right T.length (show k+1 ≤ h from hgt))

theorem shifted_vector (L R : List α) (hb : b.length < T.length) (hd : copies T k = d++b) :
    FourDegrees L a d b (b++copies T l) c R 2 1 1 (if h = k then 1 else 2) := by
  have h₀ := F.original_vector L R
  constructor
  · simpa only [baseWord,exchanged,hd,F.ab,List.append_assoc] using F.exchange_1L L R hb hd
  · simpa only [hd,List.append_assoc] using h₀.first_right
  · simpa only [hd,List.append_assoc] using h₀.second_left
  · simpa only [baseWord,rightWord,hd,List.append_assoc] using F.exchange_2R L R hb

theorem repair (L R : List α)
    (hw : Exact 3 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R)) :
    ∃ d, 0 < d.length ∧ copies T k = d++b ∧
      baseWord T k l = d++(b++copies T l) ∧
      core T a b c k l = a++d++b++(b++copies T l)++c ∧
      Exact 3 (a++b++c) (L++(d++(b++copies T l))++R)
        (L++(a++d++b++(b++copies T l)++c)++R) ∧
      FourDegrees L a d b (b++copies T l) c R 2 1 1 2 := by
  have hc := F.necessary L R hw
  obtain ⟨d,hpos,hd⟩ := F.separator hc.1
  have hv : baseWord T k l = d++(b++copies T l) := by simp only [baseWord,hd,List.append_assoc]
  have hw' : core T a b c k l = a++d++b++(b++copies T l)++c := by
    simp only [core,hd,List.append_assoc]
  refine ⟨d,hpos,hd,hv,hw',by rw [← hv,← hw']; exact hw,?_⟩
  have hne : h ≠ k := Nat.ne_of_lt hc.2.1
  simpa only [if_neg hne] using F.shifted_vector L R hc.1 hd

end Family
end Hughes
