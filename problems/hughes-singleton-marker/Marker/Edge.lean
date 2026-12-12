import Marker.BaseWindow

/-!
# Realizing the number of non-x letters at an exterior cut

All non-x letters of the inserted projection precede the base marker.
An earlier placement of the marker faces a budget constraint and
requires a specific suffix just before the last non-x letter.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a b s t u v w : List α} {p q i j f : Nat}

theorem run_before (h : u++y::v = run x i++w) (hy : y ≠ x) :
    ∃ c, u = run x i++c := by
  rcases List.append_eq_append_iff.mp h with ⟨c,hc,he⟩|⟨c,hc,_⟩
  · cases c with
    | nil => exact ⟨[],by simpa using hc.symm⟩
    | cons z c =>
      obtain rfl : y=z := (List.cons.inj he).1
      exact False.elim (hy (run_mem (n:=i) (by rw [hc]; simp)))
  · exact ⟨c,hc⟩

variable [DecidableEq α]

theorem split_edge (hy : y ≠ x) (h : u++y::v = run x q++y::(run x i++w)) :
    u = run x q ∨ ∃ c, u = run x q++y::(run x i++c) := by
  by_cases hu : other x u = 0
  · exact Or.inl (match_nonx h (by simp [hu]) hy hy).1
  obtain ⟨b,rfl⟩ := beyond h.symm (by simp; omega : other x (run x q) < other x u)
  rw [List.append_assoc,List.cons_append] at h
  obtain ⟨c,rfl⟩ := run_before (List.cons.inj (List.append_cancel_left h)).2 hy
  exact Or.inr ⟨c,rfl⟩

theorem edge_cost (hy : y ≠ x) (hz : z ≠ x)
    (h : Weave (run x q) u (run x (q+f)++y::(run x (i+j)++w)))
    (hv : u++b = run x (i+f)++z::a.reverse) :
    z = y ∧ i ≤ q ∧ ∃ c, a = c++run x j := by
  obtain ⟨rfl,c,m,hc,hs,hm,hk⟩ := anchor h hv (by simp) hy hz
  simp at hk
  obtain ⟨d,e,t,g,hd,hf,hl,_⟩ := hs.split (a:=run x (i+j)) (b:=w) rfl
  obtain ⟨_,_,hd'⟩ := split_run hd.symm
  obtain ⟨_,hf',hj⟩ := hl.run_output
  refine ⟨rfl,by omega,b.reverse++g.reverse++run x (t.length-j),?_⟩
  have ha := congrArg List.reverse hc
  rw [hf,List.reverse_reverse,List.reverse_append,List.reverse_append,hf',run_reverse] at ha
  rw [ha,List.append_assoc,List.append_assoc,
    ← run_add,Nat.sub_add_cancel (by omega : j ≤ t.length)]

theorem edge_witness (hy : y ≠ x) (hz : z ≠ x) (hp : other x a ≤ p)
    (guard : z=y → i ≤ q → ∀ c, a ≠ c++run x (p-other x a)) :
    Attained (a++z::run x (i+f)) (run x p++[y]++run x q) (other x a+1+occupied f) := by
  obtain ⟨s,hs⟩ := free_first x (a++[z]) (Nat.le_refl (other x a)) (by simp [other,hz])
  have he := hs.stretch i (p-other x a)
  rw [Nat.add_sub_of_le hp,List.append_assoc,List.singleton_append] at he
  obtain ⟨j,hj,_,hj'⟩ := he.expansion.dual_slots
  have hf : Insert (occupied f) (run x f) (run x q) (run x (q+f)) := by
    by_cases h₀ : f=0
    · simpa [occupied,h₀] using Insert.zero (run x q)
    · simpa [occupied,h₀,run_add] using one (run x q) [] (run x f)
  have hi := base_join hj' hf y
  rw [run_reverse,run_reverse,List.append_assoc,List.cons_append,←run_add] at hi
  refine ⟨_,exact_by_masks hi (by omega) (by omega) ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,r,hL,hR,hv,hw,heq⟩ := base_split hm₁ hm₂ hm₀
  have hv' : ins r++(ins l).reverse = run x (i+f)++z::a.reverse := by
    simpa using congrArg List.reverse hv.symm
  have hw' : showWord r++y::(showWord l).reverse =
      run x (q+f)++y::(run x (i+(p-other x a))++s.reverse) := by
    simpa using congrArg List.reverse hw.symm
  have hr := (mask_weave r).swap
  rw [hR] at hr
  rcases split_edge hy hw' with hr'|⟨c,hc⟩
  · rw [hr'] at hr hw
    obtain ⟨_,hi,hl⟩ := hr.run_output
    rw [run_len] at hl
    have hlo : occupied f ≤ starts false r := by
      by_cases hc : starts false r=0
      · have hk := mask_insert r
        rw [hc] at hk
        have hn : ∀ {a b c : List α}, Insert 0 a b c → a=[] := by
          intro a b c h
          cases h
          rfl
        rw [hn hk,List.length_nil] at hl
        simp [occupied,show f=0 by omega]
      · unfold occupied
        split <;> omega
    rw [show (ins r).length=f by omega] at hi
    rw [hi,run_reverse] at hv
    have hv₀ := List.append_cancel_right (show (a++z::run x i)++run x f = ins l++run x f by
      simpa [run_add] using hv)
    rw [run_reverse] at hw
    have hw₀ := List.append_cancel_right hw
    rw [hv₀,hw₀] at he
    have := he.cost hL
    omega
  · rw [hc] at hr
    obtain ⟨hyz,hi,c,hc⟩ := edge_cost hy hz hr hv'
    exact False.elim (guard hyz hi c hc)

end Hughes.Gap
