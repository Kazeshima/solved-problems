import ConvexGrowth.Seam

/-! The two block seams and the endpoints exposed by opening the top
edge. Coordinates include the translation amount in each concatenation. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List

variable {a b k m j y z : ℕ} {p q : List ℕ}

theorem frames (h : Good k (a::p++[b])) (hp : p ≠ [])
    (hy : ∀ x ∈ p, y+x ≤ 2*a+k) (hz : ∀ x ∈ p, z+x ≤ 2*b+k) :
    Good k (y::a::p++[b,z]) := by
  have hh : Good k (y::a::p++[b]) := by
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons x t => exact good_cons.mpr ⟨hy x (by simp),h⟩
  have hr : Good k (b::p.reverse++[a,y]) := by simpa using hh.rev
  have ht : Good k (z::b::p.reverse++[a,y]) := by
    cases he : p.reverse with
    | nil => exact False.elim (hp (by simpa using congrArg reverse he))
    | cons x t =>
      rw [he] at hr
      have hx : x ∈ p := mem_reverse.mp (by simp [he])
      exact good_cons.mpr ⟨hz x hx,hr⟩
  simpa using ht.rev

theorem path_splice (hk : k ≥ 3) (hm : 2 ≤ m)
    (hp : Good k (p++[m-2,m-1])) (hq : Good k (m::(m+3)::q)) :
    Good k (p++(m-2)::(m-1)::m::(m+3)::q) := by
  apply seam.mpr
  refine ⟨hp,?_⟩
  exact good_cons.mpr ⟨by omega,good_cons.mpr ⟨by omega,hq⟩⟩

theorem cycle_splice (hk : k ≥ 3) (hm : 4 ≤ m) (hj : j+1 ≤ k)
    (hp : Cycle k (m-2) p (m-3)) (hq : Cycle k m q (m+j))
    (hne : p ≠ []) (hs : ∀ x ∈ p, x+4 ≤ m) :
    Cycle k (m-2) (p++(m-3)::m::q) (m+j) := by
  have hl := frames (y:=m+j) (z:=m) hp.openPath hne
    (by intro x hx; have := hs x hx; omega) (by intro x hx; have := hs x hx; omega)
  have hu : Good k ((m-3)::m::q++[m+j,m-2]) := by
    have hh := lower_last (p:=(m+j)::m::q++[m+j]) (b:=m) (a:=m-2)
      (k:=k) (by simpa [Cycle] using hq) (by omega)
    simp only [cons_append,List.append_assoc,singleton_append] at hh
    exact good_lower_first hh (by omega)
  have := (seam (p:=(m+j)::(m-2)::p) (q:=q++[m+j,m-2])).mpr ⟨hl,hu⟩
  simpa [Cycle] using this

theorem final_top (hk : k ≥ 3) (hm : 4 ≤ m)
    (hp : Cycle k (m-2) p (m-3)) (hne : p ≠ []) (hs : ∀ x ∈ p, x+4 ≤ m)
    (hy : y < m) (hz : z < m) :
    Good k (y::(m-2)::p++[m-3,z]) :=
  frames hp.openPath hne (by intro x hx; have := hs x hx; omega)
    (by intro x hx; have := hs x hx; omega)

end ConvexGrowth
