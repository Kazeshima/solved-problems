import Singleton.Period

/-!
# The shortest nonempty commuting word

Every word commuting with a fixed nonempty word P is a power of
the same primitive T. We use a shortest positive element of the
centralizer and remove that prefix repeatedly.
-/

namespace Hughes.Separation
variable {α : Type} {T P X Y Z W : List α}

theorem commute_copies (h : X++Y=Y++X) (n : Nat) :
    X++copies Y n = copies Y n++X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies,←List.append_assoc,h,List.append_assoc,List.append_assoc,ih]

theorem self_copies (X : List α) (n : Nat) : X++copies X n=copies X n++X :=
  commute_copies rfl n

private theorem prefix_of_length (h : X++Z=Y++W) (hle : X.length ≤ Y.length) :
    ∃ B, Y=X++B := by
  rcases List.append_eq_append_iff.mp h with ⟨B,hB,_⟩|⟨B,hB,_⟩
  · exact ⟨B,hB⟩
  · have := congrArg List.length hB
    rw [List.length_append] at this
    have : B=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[],by simp [hB,this]⟩

structure Shortest (T P : List α) : Prop where
  positive : 0 < T.length
  commute : T++P=P++T
  minimal : ∀ X : List α, 0 < X.length → X++P=P++X → T.length ≤ X.length

private theorem find_shortest (hp : 0 < P.length) : ∃ T, Shortest T P := by
  have aux : ∀ n : Nat, ∀ X : List α, X.length ≤ n → 0 < X.length → X++P=P++X →
      ∃ T, Shortest T P := by
    intro n
    induction n with
    | zero => intro X h h'; omega
    | succ n ih =>
      intro X h h' hc
      by_cases hm : ∀ Y : List α, 0 < Y.length → Y++P=P++Y → X.length ≤ Y.length
      · exact ⟨X,h',hc,hm⟩
      apply Classical.byContradiction
      intro hn
      apply hm
      intro Y hy he
      by_cases hle : X.length≤Y.length
      · exact hle
      exact False.elim (hn (ih Y (by omega) hy he))
  exact aux P.length P (Nat.le_refl _) hp rfl

theorem Shortest.powers (h : Shortest T P) (hp : 0 < P.length) (hx : X++P=P++X) :
    ∃ n, X=copies T n := by
  obtain ⟨A,hA⟩ := prefix_of_length h.commute (h.minimal P hp rfl)
  generalize hs : X.length = s
  induction s using Nat.strongRecOn generalizing X with
  | ind s ih =>
    by_cases hz : 0 < X.length
    · have htx := h.minimal X hz hx
      have hh : ∃ B, X=T++B := by
        by_cases hle : P.length ≤ X.length
        · obtain ⟨B,hB⟩ := prefix_of_length hx.symm hle
          exact ⟨A++B,by rw [hB,hA,List.append_assoc]⟩
        obtain ⟨B,hB⟩ := prefix_of_length hx (by omega)
        exact prefix_of_length (hA.symm.trans hB) htx
      obtain ⟨B,rfl⟩ := hh
      rw [List.append_assoc,←List.append_assoc P,h.commute.symm,List.append_assoc] at hx
      have := h.positive
      rw [List.length_append] at hs
      obtain ⟨i,hi⟩ := ih B.length (by omega) (List.append_cancel_left hx) rfl
      exact ⟨i+1,by rw [copies,←hi]⟩
    · exact ⟨0,List.eq_nil_of_length_eq_zero (by omega)⟩

theorem root_commuting (hp : 0 < P.length) :
    ∃ T, Primitive T ∧ ∃ k, 0<k ∧ P=copies T k ∧
      ∀ X : List α, X++P=P++X → ∃ h, X=copies T h := by
  obtain ⟨T,ht⟩ := find_shortest hp
  obtain ⟨k,hk⟩ := ht.powers hp (X:=P) rfl
  have hp' : 0<k := by
    cases k with
    | zero => simp [hk] at hp
    | succ k => omega
  refine ⟨T,⟨ht.positive,?_⟩,k,hp',hk,fun _ => ht.powers hp⟩
  intro z n h
  have hh : T.length=n*z.length := by rw [h,copies_len]
  have := ht.positive
  have hz : 0 < z.length := by
    by_cases hz : z.length=0
    · rw [hz,Nat.mul_zero] at hh
      omega
    · omega
  have hle := ht.minimal z hz (by rw [hk,h]; exact commute_copies (self_copies z n) k)
  by_cases hn : n ≤ 1
  · exact hn
  have hm := Nat.mul_le_mul_right z.length (by omega : 2≤n)
  omega

end Hughes.Separation
