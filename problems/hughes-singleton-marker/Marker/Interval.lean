import Marker.Maximum

/-!
# No gaps with an arbitrary single exceptional letter

An omitted positive degree below a higher one would have to be
p+q. The degree p+q+1 criterion forces a base window contradicting
the local necessary conditions on a missing degree.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a v : List α} {i p q n : Nat}

theorem flank_end (h : 0 < i) (x y : α) (a : List α) :
    (flank x a y i).getLast? = some x := by
  cases i with
  | zero => omega
  | succ i =>
    unfold flank
    rw [run_end,← List.cons_append,← List.append_assoc,List.getLast?_concat]

theorem flank_positive (h : (flank x a y i).getLast? ≠ some y) : 0 < i := by
  cases i with
  | zero => exact False.elim (h (by simp [flank]))
  | succ i => omega

theorem window_witness [DecidableEq α] {rev : Bool} (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (h : Window x y (p+offset rev) (q+offset rev) v) : Target rev x y p q v (p+q) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨l,r,i,rfl,hl,hr,ha,hb⟩ := h
  obtain ⟨a,z,j,rfl,hz⟩ := last_other (by omega : 0 < other x l)
  let d := p-1
  let e := q-1
  have hd : d < p := by unfold d; omega
  have he : e < q := by unfold e; omega
  have h₀ : d+e+2 = p+q := by unfold d e; omega
  have h₁ : d+offset rev ≤ other x a := by
    simp [other,flank,hz] at ha
    omega
  cases i with
  | zero =>
    obtain ⟨b,t,k,rfl,ht⟩ := last_other (by omega : 0 < other x r)
    have h₂ : e+offset rev ≤ other x b := by
      simp [other,flank,ht] at hb
      omega
    have hm : Absent rev x y p q (frame x a z (j+k) t b) (d+e+2) := by
      unfold Absent
      rw [h₀,frame_split]
      simpa using hn
    obtain ⟨_,_,rfl,rfl,_,_,hsmall⟩ := hm.necessary hz ht hy h₁ h₂ hd he
    have := flank_positive hl
    have := flank_positive hr
    omega
  | succ i =>
    have h₂ : e+offset rev < other x (r++run y i) := by
      rw [other_append]
      omega
    have hm : Absent rev x y p q (frame x a z j y (r++run y i)) (d+e+2) := by
      unfold Absent
      rw [h₀]
      simpa [flank,frame,run_succ] using hn
    obtain ⟨_,_,rfl,_⟩ := hm.necessary hz hy hy h₁ (by omega) hd he
    obtain ⟨b,t,k,hb',ht⟩ := last_other (by omega : 0 < other x (r++run z i))
    have h₃ : e+offset rev ≤ other x b := by
      rw [hb'] at h₂
      simp [other,flank,ht] at h₂
      omega
    have hm' : Absent rev x z p q (frame x (flank x a z j) z k t b) (d+e+2) := by
      unfold Absent
      rw [h₀]
      have ht' := congrArg List.reverse hb'
      simp [flank] at ht'
      simpa [frame,run_succ,← ht'] using hn
    obtain ⟨_,_,_,_,hleft,_⟩ := hm'.necessary hz ht hz (by omega) h₃ hd he
    exact hleft (flank_end (flank_positive hl) _ _ _)

theorem boundary_witness [DecidableEq α] (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    (h : Window x y p q v) : Attained (run x p++[y]++run x q) v (p+q) :=
  window_witness (rev:=false) hy hp hq h

theorem marker_interval (h : Attained (run x p++[y]++run x q) v n) :
    ∀ k, 0 < k → k ≤ n → Attained (run x p++[y]++run x q) v k := by
  classical
  by_cases hy : y=x
  · subst y
    rw [← run_end,← run_add] at h ⊢
    exact one_common_interval
      (fun _ ha _ _ hb _ => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hp : p=0
  · subst p
    simpa using initial_interval (x:=x) (y:=y) (p:=q) h
  by_cases hq : q=0
  · subst q
    simp only [run_zero,List.append_nil] at h ⊢
    exact terminal_interval h
  intro k hk hkn
  by_cases he : k=n
  · subst k
    exact h
  obtain ⟨w,hw⟩ := h
  obtain ⟨h₁,h₂⟩ := marker_bound hw
  by_cases hb : k < p+q
  · exact below_boundary hy (by omega) (by omega) hk hb (by omega)
  obtain rfl : k = p+q := by omega
  rw [show n = p+q+1 by omega] at hw
  exact boundary_witness hy (by omega) (by omega) (window_of_full hy hw)

end Hughes.Gap
