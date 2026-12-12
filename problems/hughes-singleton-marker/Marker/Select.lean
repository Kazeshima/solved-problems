import Marker.Obstruction

/-!
# Choosing a gap with enough letters on both sides

The construction attains every positive k at most the number of
non-x letters whenever k is strictly below p+q. Thus only the
boundary k = p+q needs information from a higher-degree word.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {v : List α} {i j p q k : Nat} [DecidableEq α]

theorem first_other (h : 0 < other x v) :
    ∃ c z w, v = run x c++z::w ∧ z ≠ x := by
  induction v with
  | nil => simp [other] at h
  | cons z v ih =>
    by_cases hz : z=x
    · subst z
      simp [other] at h
      obtain ⟨c,t,w,rfl,ht⟩ := ih h
      exact ⟨c+1,t,w,by rw [run_succ,List.cons_append],ht⟩
    · exact ⟨0,z,v,rfl,hz⟩

theorem last_other (h : 0 < other x v) :
    ∃ a z i, v = flank x a z i ∧ z ≠ x := by
  obtain ⟨i,z,w,he,hz⟩ := first_other (x:=x) (v:=v.reverse) (by rwa [other_reverse])
  exact ⟨w.reverse,z,i,by simpa [flank] using congrArg List.reverse he,hz⟩

theorem nth_other (h : i < other x v) :
    ∃ a z w, v = a++z::w ∧ z ≠ x ∧ other x a = i := by
  induction i generalizing v with
  | zero =>
    obtain ⟨c,z,w,he,hz⟩ := first_other h
    exact ⟨run x c,z,w,he,hz,other_run _ _⟩
  | succ i ih =>
    obtain ⟨c,z,w,rfl,hz⟩ := first_other (by omega : 0 < other x v)
    simp [other,hz] at h
    obtain ⟨a,t,w,rfl,ht,ha⟩ := ih (v:=w) (by omega)
    refine ⟨run x c++z::a,t,w,by simp,ht,?_⟩
    simp [other,hz,ha,Nat.add_comm]

theorem choose_frame (h : i+j+2 ≤ other x v) :
    ∃ a z c t b, v = frame x a z c t b ∧ z ≠ x ∧ t ≠ x ∧
      i ≤ other x a ∧ j ≤ other x b := by
  obtain ⟨a,z,w,rfl,hz,ha⟩ := nth_other (by omega : i < other x v)
  simp [other,hz] at h
  obtain ⟨c,t,b,rfl,ht⟩ := first_other (by omega : 0 < other x w)
  refine ⟨a,z,c,t,b.reverse,by simp [frame],hz,ht,by omega,?_⟩
  rw [other_reverse]
  simp [other,ht] at h
  omega

theorem Absent.boundary {rev : Bool} (h : Absent rev x y p q v k)
    (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (hk : 2 ≤ k) (hm : k ≤ p+q) (hv : k+offset rev+offset rev ≤ other x v) : k = p+q := by
  let i := min (k-2) (p-1)
  let j := k-2-i
  have he : k = i+j+2 := by unfold j i; omega
  have hi : i < p := by unfold i; omega
  have hj : j < q := by unfold j i; omega
  obtain ⟨a,z,c,t,b,rfl,hz,ht,ha,hb⟩ := choose_frame
    (by omega : i+offset rev+(j+offset rev)+2 ≤ other x v)
  have hh : Absent rev x y p q (frame x a z c t b) (i+j+2) := by rwa [← he]
  obtain ⟨h₁,h₂,_⟩ := hh.necessary hz ht hy ha hb hi hj
  omega

theorem Missing.boundary (h : Missing x y p q v k)
    (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (hk : 2 ≤ k) (hm : k ≤ p+q) (hv : k ≤ other x v) : k = p+q :=
  Absent.boundary (rev:=false) h hy hp hq hk hm hv

theorem below_boundary (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (hm : k < p+q) (hv : k ≤ other x v) :
    Attained (run x p++[y]++run x q) v k := by
  by_cases he : k=1
  · subst k
    exact one_attained _ _
  apply Classical.byContradiction
  intro hn
  have hh : Missing x y p q v k := hn
  have := hh.boundary hy hp hq (by omega) (by omega) hv
  omega

end Hughes.Gap
