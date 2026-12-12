import NoGap.DualUpper
import NoGap.DualBound

/-!
# Witnesses with a prescribed number of enlarged gaps
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {p d n j : Nat}

theorem exact_by_masks (h : Insert j u v w) (hn : 0 < n) (hj : j ≤ n)
    (hl : ∀ m : Mask α, ins m = u → base m = v → showWord m = w → n ≤ starts false m) :
    Exact n u v w := by
  have hh : ∀ i, Insert i u v w → n ≤ i := by
    intro i hi
    obtain ⟨m,hu,hv,hw,hc⟩ := insert_mask hi
    exact Nat.le_trans (hl m hu hv hw) hc
  obtain rfl : j = n := Nat.le_antisymm hj (hh _ h)
  exact ⟨hn,h,fun i _ => hh i⟩

variable [DecidableEq α]

theorem free_first (x : α) (v : List α) (hp : d ≤ p) (hv : d < other x v) :
    ∃ w, FreeFirst x v w p d := by
  induction v with
  | nil => simp [other] at hv
  | cons z v ih =>
    by_cases hz : z=x
    · subst z
      simp [other] at hv
      obtain ⟨w,a,z,l,r,hh,rfl,rfl,he⟩ := ih hv
      refine ⟨run x (a+1)++z::r,a+1,z,l,r,hh,?_,rfl,he⟩
      rw [run_succ,List.cons_append]
    · simp [other,hz] at hv
      obtain ⟨w,hh⟩ := expand_any x v hp (by omega)
      exact ⟨z::w,0,z,v,w,hz,rfl,rfl,hh⟩

theorem dual_end (ht : u.getLast? ≠ some y)
    (hp : d ≤ p) (hu : d < other x u) : Attained u (run x p++[y]) (d+1) := by
  obtain ⟨w,h⟩ := free_first x u hp hu
  obtain ⟨j,hj,_,hh⟩ := h.expansion.dual_slots
  refine ⟨_,exact_by_masks (append_base hh [y]) (Nat.succ_pos d) hj ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,c,rfl,hl⟩ := mask_last hm₀
  cases c with
  | true =>
    have he : u = ins l++[y] := by simpa [ins] using hm₁.symm
    exact False.elim (ht (by rw [he]; simp))
  | false =>
    have he : ins l = u := by simpa [ins] using hm₁
    have hv : base l = run x p := by simpa [base] using hm₂
    exact h.lower (m:=l) (t:=0) (by simpa using hl) he (fun z hz => run_mem (hv ▸ hz))
      (Or.inl rfl)

end Hughes.Gap
