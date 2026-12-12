import Marker.Charge

/-!
# Joining two expansions around a marker

Place the added letters in both innermost gaps next to the marker
and together with it. All other charged gaps cost one slot each.
-/

namespace Hughes.Gap.Expansion
variable {α : Type} {x y : α} {l r s t : List α} {p q d e : Nat}

theorem bundle (h : Expansion x l s p d) (a : List α) :
    Insert (d+1) (run x p++a) l (s++a) := by
  induction h with
  | last b p =>
    rw [run_add]
    simpa using one (run x b) [] (run x p++a)
  | @gap v w p d i j z hz h ih =>
    cases j with
    | zero => simpa [occupied] using prepend_base ih (run x i++[z])
    | succ j =>
      have hh := Insert.step (run x i) (run x (j+1)) (prepend_base ih [z])
      rw [run_add x i,run_add x (j+1)]
      simpa [occupied,Nat.add_comm 1] using hh

theorem join (h : Expansion x l s p d) (h' : Expansion x r t q e) (y : α) :
    Insert (d+e+1) (run x p++[y]++run x q) (l++r.reverse) (s++[y]++t.reverse) := by
  induction h with
  | last b p =>
    have hh := reverse_insert (h'.bundle ([y]++run x p))
    have ht := prepend_base hh (run x b)
    rw [run_add]
    simpa using ht
  | @gap v w p d i j z hz h ih =>
    cases j with
    | zero => simpa [occupied] using prepend_base ih (run x i++[z])
    | succ j =>
      have hh := Insert.step (run x i) (run x (j+1)) (prepend_base ih [z])
      rw [run_add x i,run_add x (j+1)]
      rw [show occupied (j+1)+d+e+1 = d+e+1+1 by simp [occupied]; omega]
      simpa using hh

end Hughes.Gap.Expansion
