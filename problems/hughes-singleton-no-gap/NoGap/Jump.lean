import NoGap.Marker

/-!
# Unbounded jumps across a single adjacent exchange

The number n is arbitrary. Swapping the final inserted y and base x
of one representation takes the degree from one to n+1. For n>0 that
initial representation is not minimum.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α}

def stairs (x y : α) : Nat → List α
  | 0 => []
  | n+1 => run x n ++ y::stairs x y n

def rises (x y : α) : Nat → List α
  | 0 => []
  | n+1 => run x (n+1) ++ y::rises x y n

theorem stair_eq (x y : α) (n : Nat) :
    run x n++y::stairs x y n = rises x y n++[y] := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stairs,rises,List.append_assoc,List.cons_append,ih]

theorem stair_mask (x y : α) (n : Nat) :
    ∃ m : Mask α, ins m = run x n ∧ base m = stairs x y n ∧ showWord m = rises x y n := by
  induction n with
  | zero => exact ⟨[],rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨m,hu,hv,hw⟩ := ih
    refine ⟨(true,x)::(ink false (run x n++[y])++m),?_,?_,?_⟩
    · simp [ins] at hu
      simp [ins,hu,run_succ]
    · simp [base] at hv
      simp [base,hv,stairs]
    · simp [hw,rises,run_succ]

theorem stair_expansion (hxy : x ≠ y) (n : Nat) :
    Expansion x (stairs x y n++[x]) (rises x y n++[x]) n n := by
  induction n with
  | zero => exact Expansion.last 1 0
  | succ n ih =>
    simpa [stairs,rises,Nat.add_comm 1,occupied] using ih.gap n 1 y (Ne.symm hxy)

theorem jump_family (hxy : x ≠ y) (n : Nat) :
    Exact 1 (run x n++[y]) (stairs x y n++[x]) (rises x y n++[y,x]) ∧
    Exact (n+1) (run x n++[y]) (stairs x y n++[x]) (rises x y n++[x,y]) := by
  constructor
  · refine ⟨by decide,?_,fun _ hj _ => hj⟩
    have hh : (run x n++[y])++(stairs x y n++[x]) = rises x y n++[y,x] := by
      simpa using congrArg (· ++ [x]) (stair_eq x y n)
    rw [← hh]
    simpa using one [] (stairs x y n++[x]) (run x n++[y])
  · have hf : Forced x y (stairs x y n++[x]) (rises x y n++[x]) :=
      Or.inl (by simp [hxy])
    simpa using (stair_expansion hxy n).forced_exact hf

theorem adjacent_jump (hxy : x ≠ y) (n : Nat) :
    ∃ m : Mask α, ∃ u v,
      ins (m++[(true,y),(false,x)]) = u ∧ base (m++[(true,y),(false,x)]) = v ∧
      ins (m++[(false,x),(true,y)]) = u ∧ base (m++[(false,x),(true,y)]) = v ∧
      Exact 1 u v (showWord (m++[(true,y),(false,x)])) ∧
      Exact (n+1) u v (showWord (m++[(false,x),(true,y)])) := by
  obtain ⟨m,hu,hv,hw⟩ := stair_mask x y n
  simp [ins,base] at hu hv
  refine ⟨m,run x n++[y],stairs x y n++[x],?_,?_,?_,?_,?_⟩
  · simp [ins,hu]
  · simp [base,hv]
  · simp [ins,hu]
  · simp [base,hv]
  · simpa [hw] using jump_family hxy n

end Hughes.Gap
