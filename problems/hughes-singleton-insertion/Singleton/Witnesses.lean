import Singleton.Bands

/-!
# Sharpness by explicit two-slot factorizations

A long overlap gives even one slot. For a short overlap we give a
witness for each way the four inequalities can fail.
-/

namespace Hughes

variable {α : Type} {T a b c : List α} {h j k l : Nat}

theorem link {a b d : List α} (e : a++b = d) (r : List α) :
    a++(b++r) = d++r := by rw [← List.append_assoc,e]

theorem powers_link (T : List α) (m n : Nat) (r : List α) :
    copies T m ++ (copies T n ++ r) = copies T (m+n) ++ r :=
  link (copies_add T m n).symm r

theorem two_of {u v w : List α} (x y z f g : List α)
    (hu : u = f++g) (hv : v = x++y++z) (hw : w = x++f++y++g++z) : Insert 2 u v w := by
  rw [hu,hv,hw]
  exact two _ _ _ _ _

namespace Family
variable (F : Family T a b c h j k l)
include F

theorem long_one (L R : List α) (hb : T.length ≤ b.length) :
    Insert 1 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  obtain ⟨n,ha⟩ := F.long_overlap hb
  have hc : a++copies T k = copies T k++a := by rw [ha,copies_commute]
  have hw : core T a b c k l = baseWord T k l ++ (a++b++c) := by
    unfold core baseWord
    rw [hc,List.append_assoc _ a b,F.ab,List.append_assoc (copies T k) (copies T h),
      copies_commute T h l]
    simp only [List.append_assoc]
  rw [hw]
  simpa only [List.append_assoc] using one (L++baseWord T k l) R (a++b++c)

theorem short_P (L R : List α) (hb : b.length < T.length) (hk : k < j) :
    Insert 2 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  obtain ⟨_,C,_,hC,_,hc⟩ := F.overlap hb
  apply two_of L (copies T l) (copies T k++R)
    (a++copies T k++b) (C++copies T (j-k-1))
  · simp only [List.append_assoc]
    rw [F.bc,link hC.symm,← copies_left T (show 0 < j-k by omega),
      ← copies_add,show k+(j-k) = j by omega]
  · unfold baseWord
    rw [copies_commute]
    simp only [List.append_assoc]
  · simp only [core,List.append_assoc]
    rw [hc,List.append_assoc,powers_link T (j-k-1) k,show j-k-1+k = j-1 by omega]

theorem short_Q (L R : List α) (hb : b.length < T.length) (hl : l < h) :
    Insert 2 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  obtain ⟨A,_,hA,_,ha,_⟩ := F.overlap hb
  apply two_of (L++copies T l) (copies T k) R
    (copies T (h-l-1)++A) (b++copies T l++c)
  · rw [F.ab]
    simp only [List.append_assoc]
    rw [link hA.symm,← List.append_assoc T (copies T l),show T ++ copies T l = copies T (l+1) by rfl,
      powers_link,show h-l-1+(l+1) = h by omega]
  · unfold baseWord
    rw [copies_commute]
    simp only [List.append_assoc]
  · simp only [core,List.append_assoc]
    rw [ha,List.append_assoc,powers_link T l (h-l-1),show l+(h-l-1) = h-1 by omega]

theorem small_l (L R : List α) (hl : l ≤ j) (hk : j ≤ k) :
    Insert 2 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  apply two_of L (copies T (k-j+l)++b) (c++R) (a++copies T (j-l)) (copies T l)
  · rw [List.append_assoc,F.bc,List.append_assoc,← copies_add,show j-l+l = j by omega]
  · simp only [baseWord,List.append_assoc]
    rw [link F.bc,powers_link,powers_link,show k-j+l+j = k+l by omega]
  · simp only [core,List.append_assoc]
    rw [powers_link,show j-l+(k-j+l) = k by omega]

theorem small_k (L R : List α) (hk : k ≤ h) (hl : h ≤ l) :
    Insert 2 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R) := by
  apply two_of (L++a) (b++copies T (l-h+k)) R (copies T k) (copies T (h-k)++c)
  · rw [F.ab,powers_link,show k+(h-k) = h by omega]
  · simp only [baseWord,List.append_assoc]
    rw [link F.ab,powers_link,powers_link,show h+(l-h+k) = k+l by omega]
  · simp only [core,List.append_assoc]
    rw [powers_link,show l-h+k+(h-k) = l by omega]

theorem necessary (L R : List α)
    (hw : Exact 3 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R)) :
    Criterion T b h j k l := by
  have hn := (exact_three hw.2.1).mp hw
  have hb : b.length < T.length := by
    apply Classical.byContradiction
    intro ht
    have := hw.2.2 1 (by decide) (F.long_one L R (by omega))
    omega
  have hk : j ≤ k := by
    apply Classical.byContradiction
    intro ht
    exact hn (F.short_P L R hb (by omega))
  have hl : h ≤ l := by
    apply Classical.byContradiction
    intro ht
    exact hn (F.short_Q L R hb (by omega))
  refine ⟨hb,?_,hk,?_,hl⟩
  · apply Classical.byContradiction
    intro ht
    exact hn (F.small_k L R (by omega) hl)
  · apply Classical.byContradiction
    intro ht
    exact hn (F.small_l L R (by omega) hk)

theorem criterion_iff (L R : List α) :
    Exact 3 (a++b++c) (L++baseWord T k l++R) (L++core T a b c k l++R)
    ↔ Criterion T b h j k l := by
  refine ⟨F.necessary L R,?_⟩
  intro hc
  exact (exact_three (three_run T a b c L R k l)).mpr ((F.pattern hc.1).no_two (gaps hc) L R)

end Family
end Hughes
