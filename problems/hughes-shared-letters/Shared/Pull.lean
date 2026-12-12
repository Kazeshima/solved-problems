import Shared.Bridge
import Shared.Barrier

/-!
At the beginning of a suffix, a disputed inserted letter can
either be extracted within a constant block or starts an excursion.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

private theorem pure_pull (h : Pure y (showWord m)) (hu : ins m = y::u) :
    ∃ p t, m = p++(true,y)::t ∧ Same m ((true,y)::(p++t)) := by
  induction m with
  | nil => contradiction
  | cons z m ih =>
    obtain ⟨b,x⟩ := z
    have e : x = y := h x (by simp)
    subst x
    cases b
    · obtain ⟨p,t,rfl,k⟩ := ih h.tail hu
      refine ⟨(false,y)::p,t,rfl,?_⟩
      rcases k with ⟨k₁,k₂,k₃⟩
      constructor
      · exact congrArg (List.cons y) k₁
      · exact k₂
      · exact congrArg (List.cons y) k₃
    · exact ⟨[],m,rfl,same_refl _⟩

theorem pull_or_twin (h : Same ((true,y)::l) ((false,y)::r)) (hc : Neat ((true,y)::l)) :
    (∃ p t, (false,y)::r = p++(true,y)::t ∧ Same l (p++t)) ∨
    (∃ k s t, l = k++s ∧ r = flip k++t ∧ Twin ((true,y)::k) ∧ Same s t) := by
  obtain ⟨u,v,s,t,h₁,h₂,hu,hs,hn,k⟩ := split_step h hc
  rcases k with hp|⟨ht,rfl⟩
  · left
    cases u with
    | nil => contradiction
    | cons z u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
      rw [hu.word] at hp
      obtain ⟨p,w,rfl,hv⟩ := pure_pull hp (show ins v = y::ins u from hu.left.symm)
      refine ⟨p,w++t,by simpa using h₂,?_⟩
      have hh := same_cancel (l:=[(true,y)]) (m:=[(true,y)]) (across hu hv) (same_refl _)
      simpa using same_app hh hs
  · right
    cases u with
    | nil => contradiction
    | cons z u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h₁
      exact ⟨_,_,_,rfl,(List.cons.inj h₂).2,ht,hs⟩

theorem pull_bridge {p q s t : Mask α}
    (h : Same l p) (e : (false,y)::q = s++(true,y)::t) (k : Same r (s++t))
    (ho : Optimal a b (p++(false,x)::(false,y)::q))
    (hs : Same (l++(false,x)::(true,y)::r) (p++(false,x)::(false,y)::q)) :
    minWalk a b (l++(true,y)::(false,x)::r) ≤ minWalk a b (l++(false,x)::(true,y)::r) + 2 := by
  have hw := walk_add_pair a b true y x p (s++t)
  have hd := walk_drop a b true y (p++s) t
  have hx := walk_drop a b false x p ((false,y)::q)
  rw [min_eq hs ho]
  apply Nat.le_trans (min_le (same_app h (same_app (same_refl [(true,y),(false,x)]) k)) _ _)
  rw [e] at hx ⊢
  simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_true] at hd hw ⊢
  omega

end Hughes.Gap.Shared
