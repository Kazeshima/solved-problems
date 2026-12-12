import Shared.Minimum
import Shared.Tile

/-!
If the two masks agree on a label immediately before a change
of letter, their source positions agree at that cut.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem piece (h : Same m n) (hc : Neat m) (hne : m ≠ []) :
    ∃ p q l r, m = p++l ∧ n = q++r ∧ Same p q ∧ Same l r ∧ p ≠ [] ∧
      ((∃ z, Pure z (showWord p)) ∨ (Twin p ∧ q = flip p)) := by
  cases m with
  | nil => contradiction
  | cons z m =>
    cases n with
    | nil => have := same_size h; simp at this
    | cons t n =>
      rcases z with ⟨b,x⟩
      rcases t with ⟨c,y⟩
      have hxy : x = y := (List.cons.inj h.word).1
      subst y
      rcases bool_cases c b with e|e <;> subst c
      · have hk := same_refl [(b,x)]
        exact ⟨_,_,m,n,rfl,rfl,hk,same_cancel h hk,by simp,Or.inl ⟨x,by simp [Pure]⟩⟩
      · obtain ⟨p,q,l,r,h₁,h₂,hp,hl,hn,k⟩ := split_step h hc
        refine ⟨p,q,l,r,h₁,h₂,hp,hl,hn,?_⟩
        rcases k with h|h
        · exact Or.inl ⟨x,h⟩
        · exact Or.inr h

private theorem cannot_cross {p q t s : Mask α} {c d e : Bool}
    (hxy : x ≠ y) (hlen : l.length = r.length)
    (hu : p++m = (l++[(c,x)])++(d,y)::t)
    (hv : q++n = (r++[(c,x)])++(e,y)::s)
    (hp : Same p q) (hk : (∃ z, Pure z (showWord p)) ∨ (Twin p ∧ q = flip p)) :
    p.length ≤ (l++[(c,x)]).length := by
  apply Nat.le_of_not_gt
  intro hh
  have hn := same_size hp
  rcases hk with ⟨z,hk⟩|⟨_,rfl⟩
  · obtain ⟨w,hp',_⟩ := extend_right
      (show (l++[(c,x),(d,y)])++t = p++m by simpa using hu.symm) (by simp at hh ⊢; omega)
    rw [hp'] at hk
    exact hxy ((hk x (by simp)).trans (hk y (by simp)).symm)
  · have eq : flip (p++m) = flip ((l++[(c,x)])++(d,y)::t) := congrArg flip hu
    simp only [flip_append,flip_cons,flip_nil] at eq
    obtain ⟨u,he,_⟩ := extend_right eq.symm (by simp [flip] at hh hn ⊢; omega)
    obtain ⟨v,hv',_⟩ := extend_right hv.symm (by simp only [List.length_append] at *; omega)
    have hlen' : (flip l).length = r.length := by simpa [flip]
    have := List.append_inj_left (he.symm.trans hv') (by simp [hlen'])
    have ht := congrArg (tl false) this
    simp at ht

theorem barrier {p q : Mask α} {c d e : Bool}
    (h : Same ((l++[(c,x)])++(d,y)::p) ((r++[(c,x)])++(e,y)::q))
    (hc : Neat ((l++[(c,x)])++(d,y)::p)) (hxy : x ≠ y) (hlen : l.length = r.length) :
    Same l r ∧ Same ((d,y)::p) ((e,y)::q) := by
  generalize he : l.length = k
  induction k using Nat.strongRecOn generalizing l r with
  | ind k ih =>
    obtain ⟨u,v,m,n,hu,hv,hs,hh,hn,hk⟩ := piece h hc (by simp)
    have hsize := same_size hs
    have hu' := cannot_cross hxy hlen hu.symm hv.symm hs hk
    by_cases hlt : u.length ≤ l.length
    · obtain ⟨a,rfl,hm⟩ := extend_right
        (show u++m = l++(c,x)::(d,y)::p by simpa using hu.symm) hlt
      obtain ⟨b,rfl,hn'⟩ := extend_right
        (show v++n = r++(c,x)::(e,y)::q by simpa using hv.symm) (by omega)
      have := List.length_pos_iff.mpr hn
      simp only [List.length_append] at he hlen
      subst m n
      rw [hu] at hc
      have h' : Same ((a++[(c,x)])++(d,y)::p) ((b++[(c,x)])++(e,y)::q) := by
        simpa using hh
      obtain ⟨he₁,he₂⟩ := ih a.length (by omega) h' (by simpa using hc.post) (by omega) rfl
      exact ⟨same_app hs he₁,he₂⟩
    · have h₁ : (l++[(c,x)]).length = u.length := by simp at hu' ⊢; omega
      have h₂ : (r++[(c,x)]).length = v.length := by simp [← hsize,← h₁,hlen]
      have h₃ := List.append_inj_left hu h₁
      have h₄ := List.append_inj_left hv h₂
      rw [← h₃,← h₄] at hs
      refine ⟨?_,same_cancel h hs⟩
      rcases hs with ⟨s₁,s₂,s₃⟩
      constructor
      · simpa using s₁
      · simpa [ins] using s₂
      · simpa [base] using s₃

end Hughes.Gap.Shared
