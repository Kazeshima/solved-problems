import Transition.Double

/-!
# Realizing the exterior capacities

After the first native run of x, a different next letter or
a short two-run prefix gives immediate rigidity. In the remaining
case an interior bound controls the native y-run, so the doubled
letter can be placed at its last position.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool} [DecidableEq α]

theorem fee_le (side : Bool) : fee side ≤ 1 := by cases side <;> decide

theorem other_const (hx : x≠y) (a : Nat) : other y (run x a)=a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [run_succ,other,hx,ih,Nat.add_comm]

theorem simple_edge (hx : x≠y) (hz : z≠x) (hk : 2≤k)
    (h : EdgeRoom side y q (run x (a+fee side)++z::V) k)
    (he : z≠y ∨ p<a) :
    Degree side x y p q (run x (a+fee side)++z::V) k := by
  have hh : (run x a++z::V).head?≠some y := by
    cases a with
    | zero =>
      have : z≠y := he.resolve_right (by omega)
      simpa using this
    | succ a => simp [run_succ,hx]
  have hi := fee_le side
  obtain ⟨hq,ht⟩ := h
  rw [other_append,other_const hx] at ht
  obtain ⟨S,hS⟩ := tight_first y (run x a++z::V) hh
    (by omega : 0<k-fee side) (by omega : k-fee side≤q)
    (by rw [other_append,other_const hx]; omega)
  rw [Nat.add_comm a,run_add,List.append_assoc]
  apply edge_degree hS hk (by omega) hh
  rw [←List.append_assoc,←run_add,Nat.add_comm (fee side)]
  exact locked hx hz (he.imp_right Or.inl)

theorem doubled_edge (hx : x≠y) (hz : z≠y) (hk : 2≤k)
    (h : EdgeRoom side y q (run x (a+fee side)++(run y (b+1)++z::V)) k)
    (hb : b<k-other y (z::V)) :
    Degree side x y p q (run x (a+fee side)++(run y (b+1)++z::V)) k := by
  let t := other y (z::V)
  let d := fee side
  let i := k-t
  have ht : 0<t := by simp [t,other,hz]; omega
  have hd : d≤1 := fee_le side
  change b<i at hb
  obtain ⟨hq,ha⟩ := h
  simp only [other_append,other_const hx,other_run, Nat.zero_add] at ha
  change k+d ≤ a+d+t at ha
  change k+1 ≤ q+d at hq
  have hi : i≤a := by unfold i; omega
  have hq' : 0<q-(k-d) := by omega
  obtain ⟨W,hW⟩ := tight_exact_count y (run y (b+1)++z::V)
    (by simp [t] : t-d≤_)
  obtain ⟨S,F,hF,hS⟩ := hW.double hx hi hb hq'
  have he : i+(t-d)=k-d := by unfold i at *; omega
  rw [he,show k-d+(q-(k-d))=q by omega] at hS
  have hh : (run x a++(run y (b+1)++z::V)).head? ≠ some y := by
    cases a with
    | zero => omega
    | succ a => simp [run_succ,hx]
  rw [Nat.add_comm a,run_add,List.append_assoc]
  apply edge_degree hS hk (by omega) hh
  rw [←List.append_assoc,←run_add,Nat.add_comm (fee side),run_succ y,List.cons_append]
  exact locked hx hx.symm (Or.inr (Or.inr
    ⟨b,z,V,F,by omega,hz,by rw [run_succ y,List.cons_append],hF⟩))

end Hughes.Gap.Transition
