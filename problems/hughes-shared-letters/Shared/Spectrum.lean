import NoGap.Classification
import Shared.Minimum
import Shared.Descent

/-!
Conclusions in the positive slot formulation of Hughes.
The zero-slot mask for the empty inserted word gives degree one.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {i j k : Nat}

theorem exact_shifts (hc : Neat m) (hk : 0 < k)
    (h : Exact (k+1) (ins m) (base m) (showWord m)) (hm : starts false m = k+1) :
    (∃ n, ShiftRight m n ∧ starts false n = k ∧ Exact k (ins m) (base m) (showWord n)) ∧
    (∃ n, ShiftLeft m n ∧ starts false n = k ∧ Exact k (ins m) (base m) (showWord n)) := by
  have he := degree_unique h
  unfold degree at he
  have ho : Best m := by
    apply optimal_iff.mpr
    rw [score_doubled,walk_cost,ch_rfl]
    omega
  constructor
  · obtain ⟨n,hs,hb⟩ := right_descent ho hc (by omega)
    have hn : starts false n = k := by have := hs.starts; omega
    refine ⟨n,hs,hn,?_⟩
    have hh := degree_exact n
    rw [degree_eq (same_refl n) hb,hn,Nat.max_eq_right hk] at hh
    unfold ins base
    rw [hs.read,hs.read]
    exact hh
  · obtain ⟨n,hs,hb⟩ := left_descent ho hc (by omega)
    have hn : starts false n = k := by have := left_cost hs; omega
    refine ⟨n,hs,hn,?_⟩
    have hh := degree_exact n
    rw [degree_eq (same_refl n) hb,hn,Nat.max_eq_right hk] at hh
    have hp (c : Bool) : readSide c m = readSide c n := by
      simpa using congrArg List.reverse (Swap.read hs c)
    unfold ins base
    rw [hp,hp]
    exact hh

theorem Protected.predecessor (hc : Protected u v) (h : Attained u v (k+1)) (hk : 0 < k) :
    Attained u v k := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨m,rfl,rfl,rfl,_⟩ := insert_mask hw.2.1
  obtain ⟨n,hs,hb,_⟩ := realizes false false m
  have he := (degree_eq hs hb).symm.trans (degree_unique hw)
  rw [hs.left,hs.right,hs.word] at hw
  obtain ⟨t,_,_,ht⟩ := (exact_shifts (neat_same hc hs) hk hw (by omega)).1
  exact ⟨_,by rw [hs.left,hs.right]; exact ht⟩

theorem Protected.interval (hc : Protected u v) (h : Attained u v j)
    (hi : 0 < i) (hj : i ≤ j) : Attained u v i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hlt : i ≤ j
    · exact ih (hc.predecessor h (by omega)) hlt
    · rwa [show i = j+1 by omega]

theorem Clean.interval (hc : Clean u v) (h : Attained u v j)
    (hi : 0 < i) (hj : i ≤ j) : Attained u v i :=
  hc.protected.interval h hi hj

theorem nodup_interval (hu : u.Nodup) (hv : v.Nodup) (h : Attained u v j)
    (hi : 0 < i) (hj : i ≤ j) : Attained u v i :=
  (Clean.from_nodup hu hv).interval h hi hj

end Hughes.Gap.Shared
