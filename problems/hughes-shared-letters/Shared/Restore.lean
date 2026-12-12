import Shared.Pull
import Shared.ArcSwap

/-!
Reassigning one excursion changes the boundary cost by at most
two switches. At a maximal upward jump both estimates are sharp.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem walk_parity (a b : Bool) (m : Mask α) : ∃ k, walk a m b = 2*k + ch a b := by
  induction m generalizing a with
  | nil => exact ⟨0,by simp⟩
  | cons z m ih =>
    obtain ⟨c,x⟩ := z
    obtain ⟨k,hk⟩ := ih c
    rw [walk_cons,hk]
    by_cases h : a = b ∧ a ≠ c
    · exact ⟨k+1,by cases a <;> cases b <;> cases c <;> simp_all [ch] <;> omega⟩
    · exact ⟨k,by cases a <;> cases b <;> cases c <;> simp_all [ch] <;> omega⟩

theorem min_parity (a b : Bool) (m : Mask α) : ∃ k, minWalk a b m = 2*k + ch a b := by
  obtain ⟨p,_,_,he⟩ := realizes a b m
  rw [he]
  exact walk_parity _ _ _

theorem Act.bound (h : Act m n) (l r : Mask α) (a b : Bool) :
    walk a (l++m++r) b ≤ walk a (l++n++r) b + 2 := by
  rw [walk_mid,walk_mid,h.switches]
  have h₁ := walk_start (tl a l) (hd r b) (!tl a l) m
  have h₂ := walk_end (!tl a l) (hd r b) (!hd r b) m
  omega

theorem restore {t : Mask α}
    (ht : Twin ((true,y)::t))
    (h : walk a (l++(false,x)::(false,y)::(flip t++r)) b + 2 <
      minWalk a b (l++(true,y)::(false,x)::(t++r))) :
    Optimal a b (l++(true,y)::(false,x)::(t++r)) ∧
    walk a (l++(true,y)::(false,x)::(t++r)) b =
      walk a (l++(false,x)::(false,y)::(flip t++r)) b + 4 ∧
    hd t false = true ∧ tl true t = false ∧ hd r b = true := by
  have k : Act ((true,y)::t) ((false,y)::flip t) := by
    obtain ⟨_,_,_,_,_,hs,_⟩ := ht
    exact .of_twin (by simp) hs
  have hu := k.bound (l++[(false,x)]) r a b
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hu
  have hv := walk_swap_pair a b false x y l (t++r)
  have hm := min_le (same_refl (l++(true,y)::(false,x)::(t++r))) a b
  obtain ⟨_,h₁⟩ := walk_parity a b (l++(false,x)::(false,y)::(flip t++r))
  obtain ⟨_,h₂⟩ := min_parity a b (l++(true,y)::(false,x)::(t++r))
  simp only [Bool.not_false] at hv
  have hh : hd (t++r) b = true := (sharp_pair (a:=a) (l:=l) (x:=x) (y:=y) (r:=t++r)
    (b:=b) (by omega)).2
  have hr : tl (hd r b) ((true,y)::t) ≠ hd r b := by
    have hw : walk a ((l++[(false,x)])++((false,y)::flip t)++r) b <
        walk a ((l++[(false,x)])++((true,y)::t)++r) b := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      omega
    rw [walk_mid,walk_mid] at hw
    exact ((k.saving (tl a (l++[(false,x)])) (hd r b)).mp (by omega)).2
  rw [ht.last false] at hr
  have ht' : tl true t = false := by simpa using ht.last false false
  have he : t ≠ [] := by intro he; simp [he] at ht'
  refine ⟨optimal_iff.mpr (by omega),by omega,?_,ht',?_⟩
  · rw [hd_append] at hh
    exact (hd_def he _ _).trans hh
  · simpa using Ne.symm hr

end Hughes.Gap.Shared
