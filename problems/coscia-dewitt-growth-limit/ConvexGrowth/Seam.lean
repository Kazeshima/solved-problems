import ConvexPatterns.Lift
import ConvexPatterns.Peak

/-! Local statements about cutting a path at an edge. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List

variable {a b c d k : ℕ} {l p q r : List ℕ}

theorem Good.front (h : Good k (p++q)) : Good k p := by
  intro u a b c v he
  exact h u _ _ _ (v++q) (by simp [he])

/-- Cutting at an edge requires keeping both labels on each side. -/
theorem seam : Good k (p++a::b::q) ↔ Good k (p++[a,b]) ∧ Good k (a::b::q) := by
  constructor
  · intro h
    refine ⟨?_,h.drop⟩
    exact Good.front (q:=q) (by simpa using h)
  · rintro ⟨hp,hq⟩
    induction p with
    | nil => exact hq
    | cons x p ih =>
      have ht := ih hp.tail
      match p with
      | [] => exact good_cons.mpr ⟨(good_cons.mp hp).1,ht⟩
      | [_] => exact good_cons.mpr ⟨(good_cons.mp hp).1,ht⟩
      | y::z::s => exact good_cons.mpr ⟨(good_cons.mp hp).1,ht⟩

theorem lower_last (hp : Good k (p++[b])) (hab : a ≤ b) : Good k (p++[a]) := by
  rw [← good_reverse,reverse_append,reverse_singleton,singleton_append]
  have hh : Good k (b::p.reverse) := by simpa using hp.rev
  exact good_lower_first hh hab

theorem snoc_iff : Good k (p++[a,b,c]) ↔ a+c ≤ 2*b+k ∧ Good k (p++[a,b]) := by
  constructor
  · intro h
    exact ⟨h p a b c [] rfl,(seam.mp h).1⟩
  · rintro ⟨h,hp⟩
    exact seam.mpr ⟨hp,good_cons.mpr ⟨h,good_short (by simp)⟩⟩

/-- Validity for paths that also use their two endpoints as neighbors. -/
def Cycle (k a : ℕ) (p : List ℕ) (z : ℕ) := Good k (z::a::p++[z,a])

theorem Cycle.openPath (h : Cycle k a p b) : Good k (a::p++[b]) := by
  apply Good.front (q:=[a])
  simpa [List.append_assoc] using h.tail

end ConvexGrowth
