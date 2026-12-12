import Shared.Plan

/-!
Grouping consecutive edits leaves unchanged letters at the joins.
If a plan saves cost, one of these groups saves cost by itself.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {l r m n : Mask α} {a b : Bool}

def Front (m n : Mask α) : Prop :=
  (m = [] ∧ n = []) ∨
    ∃ (z : Bool × α) (l r : Mask α), m = z::l ∧ n = z::r ∧ Plan l r

private theorem Plan.first (h : Plan m n) :
    Front m n ∨ ∃ u v l r, m = u++l ∧ n = v++r ∧ Headed u v ∧ Front l r := by
  induction h with
  | nil => exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  | keep z h _ => exact Or.inl (Or.inr ⟨z,_,_,rfl,rfl,h⟩)
  | edit k _ ih =>
    right
    rcases ih with hf|⟨u,v,l,r,rfl,rfl,ht,hf⟩
    · exact ⟨_,_,_,_,rfl,rfl,k,hf⟩
    · exact ⟨_,_,l,r,by simp,by simp,k.append ht,hf⟩

def Saving (a b : Bool) (m : Mask α) : Prop :=
  ∃ l p r q, m = l++p++r ∧ Headed p q ∧
    hd p (tl a l) ≠ tl a l ∧ tl (hd r b) p ≠ hd r b

theorem Saving.pre (u : Mask α) (h : Saving (tl a u) b m) : Saving a b (u++m) := by
  obtain ⟨l,p,r,q,rfl,hp,hl,hr⟩ := h
  exact ⟨u++l,p,r,q,by simp,hp,by simpa,hr⟩

theorem Plan.saving (h : Plan m n) (hw : walk a n b < walk a m b) :
    Saving a b m := by
  generalize he : m.length = k
  induction k using Nat.strongRecOn generalizing a m n with
  | ind k ih =>
    rcases h.first with (⟨rfl,rfl⟩|⟨⟨c,x⟩,s,t,rfl,rfl,hs⟩)|⟨u,v,l,r,rfl,rfl,hu,hf⟩
    · omega
    · simp only [walk_cons] at hw
      have hh := ih s.length (by simp at he;omega) (a:=c) hs (by omega) rfl
      exact Saving.pre [(c,x)] hh
    · by_cases hk : walk (tl a ([] : Mask α)) v (hd l b) <
          walk (tl a ([] : Mask α)) u (hd l b)
      · have hk' := (hu.toAct.saving _ _).mp hk
        exact ⟨[],u,l,v,rfl,hu,hk'⟩
      simp only [tl_nil] at hk
      rcases hf with ⟨rfl,rfl⟩|⟨⟨c,x⟩,s,t,rfl,rfl,hs⟩
      · simp at hw hk
        omega
      · rw [walk_app',walk_app'] at hw
        simp only [hd_cons,walk_cons] at hw hk
        have hh := ih s.length (by simp at he;omega) (a:=c) hs (by omega) rfl
        rw [show u++(c,x)::s = (u++[(c,x)])++s by simp]
        exact Saving.pre _ (by simpa using hh)

theorem Saving.improve (h : Saving a b m) : ∃ n, Same m n ∧ walk a n b < walk a m b := by
  obtain ⟨l,p,r,q,rfl,hp,hl,hr⟩ := h
  refine ⟨_,same_app (same_app (same_refl l) hp.same) (same_refl r),?_⟩
  have hh := (hp.toAct.saving (tl a l) (hd r b)).mpr ⟨hl,hr⟩
  rw [walk_mid,walk_mid]
  omega

end Hughes.Gap.Shared
