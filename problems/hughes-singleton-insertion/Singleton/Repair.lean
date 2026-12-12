import Singleton.Witnesses
import Singleton.Swap

/-!
# The 1L exchange after relabeling

For every short overlap, including when the original mask was not
minimum, the new first left exchange has degree exactly two.
-/

namespace Hughes.Family

variable {α : Type} {T a b c d : List α} {h j k l : Nat}
  (F : Family T a b c h j k l)
include F

theorem separator (hb : b.length < T.length) :
    ∃ d, 0 < d.length ∧ copies T k = d++b := by
  obtain ⟨A,_,ha,_⟩ := F.overlap hb
  have he := congrArg List.length ha
  rw [List.length_append] at he
  refine ⟨copies T (k-1)++A,by rw [List.length_append]; omega,?_⟩
  rw [List.append_assoc,← ha]
  exact copies_right _ F.pos.2.2.2.1

theorem swapped_family (hb : b.length < T.length) (hd : copies T k = d++b) :
    Family T d b c k j h l := by
  have hp := Nat.le_mul_of_pos_left T.length F.pos.2.2.2.1
  have he := congrArg List.length hd
  rw [copies_len,List.length_append] at he
  exact ⟨F.prim,⟨by omega,F.pos.2.1,F.pos.2.2.1,F.positive.1,F.pos.2.2.2.2⟩,hd.symm,F.bc⟩

theorem exchange_1L (L R : List α) (hb : b.length < T.length)
    (hd : copies T k = d++b) :
    Exact 2 (a++b++c) (L++baseWord T k l++R) (L++exchanged T d b c h l++R) := by
  obtain F' := F.swapped_family hb hd
  apply exact_two
  · apply two_of (L++d) (b++copies T l) R (a++b) c
    · rfl
    · simp only [baseWord,hd,List.append_assoc]
    · rw [F.ab]
      simp only [exchanged,List.append_assoc]
  · have eq : (core T d b c h l).length = (a++b++c).length+(baseWord T k l).length := by
      have ha := F.lengths
      have he := F'.lengths
      simp only [core,baseWord,List.length_append,copies_len]
      omega
    exact (F.pattern hb).swapped_no_one (F'.pattern hb) (Nat.add_comm _ _) L R eq

end Hughes.Family
