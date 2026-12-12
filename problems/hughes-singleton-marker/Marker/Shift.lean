import Marker.Edge

/-!
# Moving a base marker at the edge

If a higher degree is attained with all non-x letters on one side,
the obstruction to the exterior witness is impossible. Otherwise
changing the occurrence of the base marker saves at least one slot.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a s v w l r t : List α} {p q i j u b n : Nat}

theorem Weave.reassign_first (h : Weave (run x p) (x::a) w) :
    Weave (run x (p+1)) a w := by
  induction p generalizing w with
  | zero =>
    rw [run_zero] at h
    rw [h.empty_left]
    exact (Weave.only a).left x
  | succ p ih =>
    rw [run_succ] at h
    rw [run_succ]
    cases h with
    | left _ h => exact (ih h).left x
    | right _ h => exact h.left x

theorem Weave.reassign (h : Weave (run x p) (a++run x i) w) :
    Weave (run x (p+i)) a w := by
  induction i generalizing p with
  | zero => simpa using h
  | succ i ih =>
    rw [run_end,←List.append_assoc] at h
    have hh := h.reverse
    rw [run_reverse,List.reverse_append] at hh
    have he : Weave (run x (p+1)) (a++run x i) w := by
      simpa using hh.reassign_first.reverse
    simpa [Nat.add_comm i 1,Nat.add_assoc] using ih he

variable [DecidableEq α]

theorem Place.shift_edge
    (hy : y ≠ x)
    (h : Place x y p q v w (flank x a y i) (run x b)
      (flank x s y (i+j)) (run x (q+b)))
    (hs : Weave (run x u) a s) (hu : u+j=p)
    (he : Exact n v (run x p++[y]++run x q) w)
    (hi : i≤q) (hc : a=l++run x j) :
    n ≤ max 1 (other x a)+1 := by
  have hh : Weave (run x p) l s := by
    rw [hc] at hs
    rw [← hu]
    exact hs.reassign
  have ht : Weave (run x q) (run x (i+b)++y::run x j)
      (run x (q+b)++y::run x (i+j)) := by
    have hw := ((Expansion.last (x:=x) j i).gap (i+b) (q-i) y hy).weave
    rwa [show i+b+(q-i)=q+b by omega,show q-i+i=q by omega,Nat.add_comm j i] at hw
  have h' : Place x y p q v w l (run x (i+b)++y::run x j) s
      (run x (q+b)++y::run x (i+j)) :=
    ⟨by simp [h.input,flank,hc,run_add,run_swap],by simp [h.output,flank],hh,ht⟩
  have hn := (h'.base_upper he).2
  simpa [hc,other,hy] using hn

end Hughes.Gap
