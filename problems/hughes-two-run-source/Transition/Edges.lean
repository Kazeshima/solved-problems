import Transition.Edge

/-!
# All exterior cases

A short first native run is covered by the interior bound. The
aligned case uses the alternating witnesses of the companion proof.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool} [DecidableEq α]

theorem aligned_edge (hx : x≠y) (hk : 2≤k)
    (h : EdgeRoom side y q (run x a++run y b) k) :
    Degree side x y p q (run x a++run y b) k := by
  obtain ⟨hq,ha⟩ := h
  simp only [other_append,other_const hx,other_run, Nat.add_zero] at ha
  have := fee_le side
  cases side <;> simp [Degree] <;> exact aligned_witness hx (by omega) (by omega)

theorem switch_edge (hx : x≠y) (hz : z≠y) (hp : 0<p) (hq : 0<q) (hk : 2≤k)
    (h : EdgeRoom side y q (run x (a+fee side)++(run y (b+1)++z::V)) k) :
    Degree side x y p q (run x (a+fee side)++(run y (b+1)++z::V)) k := by
  by_cases ha : p<a
  · rw [run_succ y,List.cons_append] at h ⊢
    exact simple_edge hx hx.symm hk h (Or.inr ha)
  by_cases hb : b<k-other y (z::V)
  · exact doubled_edge hx hz hk h hb
  obtain ⟨hc,ht⟩ := h
  simp only [other_append,other_const hx,other_run,Nat.zero_add] at ht
  apply interior hp hq hk
  refine ⟨run x (a+fee side)++run y (b+1),z::V,by simp,?_,?_,?_⟩
  · simp [other_const hx.symm]
  · simp [other,hz]; omega
  · have := fee_le side
    rw [other_append,other_run,other_const hx.symm]
    omega

theorem after_x (hx : x≠y) (hz : z≠x) (hp : 0<p) (hq : 0<q) (hk : 2≤k)
    (h : EdgeRoom side y q (run x (a+fee side)++z::V) k) :
    Degree side x y p q (run x (a+fee side)++z::V) k := by
  by_cases he : z=y
  · subst z
    by_cases ht : other y (y::V)=0
    · have h₀ := zero_other ht
      rw [h₀] at h ⊢
      exact aligned_edge hx hk h
    obtain ⟨b,t,B,ht',hh⟩ := first_gap y (y::V) (by omega)
    cases b with
    | zero => exact False.elim (ht' (List.cons.inj hh).1.symm)
    | succ b =>
      rw [hh] at h ⊢
      exact switch_edge hx ht' hp hq hk h
  exact simple_edge hx hz hk h (Or.inl he)

theorem edge (hx : x≠y) (hp : 0<p) (hq : 0<q) (hk : 2≤k)
    (h : EdgeRoom side y q V k) : Degree side x y p q V k := by
  by_cases hv : other x V=0
  · have he : V=run x V.length++run y 0 := by simpa using zero_other hv
    rw [he] at h ⊢
    exact aligned_edge hx hk h
  obtain ⟨a,z,L,hz,rfl⟩ := first_gap x V (by omega)
  by_cases ha : fee side ≤ a
  · rw [←Nat.sub_add_cancel ha] at h ⊢
    exact after_x hx hz hp hq hk h
  have := fee_le side
  have ha' : a=0 := by omega
  subst a
  obtain ⟨hc,ht⟩ := h
  simp [other] at ht
  apply interior hp hq hk
  refine ⟨[z],L,rfl,?_,?_,?_⟩
  · simp [other,hz]
  · split at ht <;> omega
  · simp [other,hz]
    split at ht <;> omega

theorem attainable (hx : x≠y) (hp : 0<p) (hq : 0<q) (hk : 2≤k)
    (h : Room side x y p q V k) : Degree side x y p q V k := by
  rcases h with hi|he|he
  · exact interior hp hq hk hi
  · exact edge hx hp hq hk he
  · simpa using (edge hx.symm hq hp hk he).flip

end Hughes.Gap.Transition
