import Singleton.Cyclic
import Singleton.RightBands

/-!
# Sharp 2R threshold

If h < k, the two outside breaks are too far apart. If k < h, an
interior cut has to match the final break to an oppositely oriented
break. A cut at the right boundary is excluded by two cyclic breaks.
-/

namespace Hughes.Pattern

variable {α : Type} {u v w z : List α} {f : Nat → Option α}
  {p q H J K D i x : Nat} (m : Pattern u v w f p q H J K D)
  (n : RightBands u v z f p q H K) (s : Split u v z i i u.length)
include m n s

theorem right_bounds (hx : Defect f p q x) : K-p+x < i ∧ i ≤ H+x := by
  have hm := m.shape
  have hn := m.border x hx
  have h₁ := m.touch s (n.first x hx) (by omega)
  have he := n.last x hx
  have h : Break z p (u.length+K-p+x) := by
    unfold Break
    rw [he.1,he.2]
    exact hx.2
  have h₂ := m.touch s h (by omega)
  omega

theorem right_interior (hi : i < v.length) (hx : Defect f p q x) :
    H-p+x < i := by
  have hm := m.shape
  have hn := m.border x hx
  have he := right_bounds m n s hx
  apply Classical.byContradiction
  intro hl
  apply n.first x hx
  rw [show H-p+x = i+(H-p+x-i) by omega,Nat.add_assoc,
    s.first (by omega) hi _ (by omega),s.first (by omega) hi _ (by omega),
    m.left _ (by omega),m.left _ (by omega),Nat.add_comm (H-p+x-i) p,m.sp]

theorem right_defect (hi : i < v.length) (hk : K+p ≤ H) (hx : Defect f p q x) :
    ∃ t, Defect f p q t ∧ i+t = K+J-q+x := by
  have hm := m.shape
  have hn := m.border x hx
  have he := right_bounds m n s hx
  have hr := right_interior m n s hi hx
  let r := u.length+K-p+x-i
  have ha : r = u.length+K-p+x-i := rfl
  have ha' := n.last x hx
  have h : Break u p r := by
    intro ht
    apply hx.2
    rw [← ha'.1,← ha'.2,show u.length+K-p+x = i+r by omega,Nat.add_assoc,
      s.first (by omega) hi r (by omega),s.first (by omega) hi (r+p) (by omega),ht]
  obtain ⟨t,ht,ht'⟩ := m.break_position h (by omega)
  exact ⟨t,ht,by omega⟩

theorem exclude_interior (hi : i < v.length) (hk : K+p ≤ H) : False := by
  obtain ⟨a,b,ha,hb,ext⟩ := m.endpoints
  have hm := m.shape
  have hn := m.border a ha
  have he := right_bounds m n s ha
  obtain ⟨t,ht,et⟩ := right_defect m n s hi hk ha
  obtain ⟨r,hr,er⟩ := right_defect m n s hi hk hb
  have hl := ext t ht
  have hu := ext r hr
  have hK : i = K+J-q := by omega
  have h' := (n.last a ha).1
  rw [show u.length+K-p+a = i+(H-p+a) by omega,
    s.first (by omega) hi _ (by omega),m.left _ (by omega),m.sH.sub m.sp (by omega)] at h'
  exact ha.2 h'.symm

theorem right_rotation (hi : i = v.length) {d : Nat}
    (h : ∀ t < u.length, z[v.length+t]? = stream u (d+t))
    (t : Nat) (hl : v.length ≤ t+p) (hr : t < v.length+u.length) :
    z[t]? = stream u (d+(u.length+t-v.length)) := by
  have hm := m.shape
  by_cases ht : t < v.length
  · have hh := h (u.length+t-v.length) (by omega)
    rw [show v.length+(u.length+t-v.length) = u.length+t by omega,n.tail t (by omega) ht] at hh
    rw [s.front _ (by omega),m.base _ ht,hh]
  · have hh := h (t-v.length) (by omega)
    rw [Nat.add_sub_of_le (by omega : v.length ≤ t)] at hh
    rw [hh,show d+(u.length+t-v.length) = d+(t-v.length)+u.length by omega,stream_period]

theorem exclude_endpoint (hi : i = v.length) (hk : K+p ≤ H) {d : Nat}
    (h : ∀ t < u.length, z[v.length+t]? = stream u (d+t)) : False := by
  obtain ⟨x,_,hx,_⟩ := m.endpoints
  have hm := m.shape
  have hn := m.border x hx
  have he := right_bounds m n s hx
  let y := H-q+K-p+x
  have hy : y = H-q+K-p+x := rfl
  have h₁ : Break z p y := n.middle x hx
  have h₂ : Break z p (y+J) := by
    unfold Break
    rw [show y+J = u.length+K-p+x by omega,(n.last x hx).1,(n.last x hx).2]
    exact hx.2
  apply m.separated (s:=d+(u.length+y-v.length)) (δ:=J) (by omega) (by omega)
  · intro ht
    apply h₁
    rw [right_rotation m n s hi h _ (by omega) (by omega),
      right_rotation m n s hi h (y+p) (by omega) (by omega),
      show d+(u.length+(y+p)-v.length) = d+(u.length+y-v.length)+p by omega,ht]
  · intro ht
    apply h₂
    rw [right_rotation m n s hi h _ (by omega) (by omega),
      right_rotation m n s hi h (y+J+p) (by omega) (by omega),
      show d+(u.length+(y+J)-v.length) = d+(u.length+y-v.length)+J by omega,
      show d+(u.length+(y+J+p)-v.length) = d+(u.length+y-v.length)+J+p by omega,ht]

omit s in
theorem right_no_one (L R : List α) (hk : H+p ≤ K ∨ K+p ≤ H) :
    ¬ Insert 1 u (L++v++R) (L++z++R) := by
  intro h
  have hm := m.shape
  obtain ⟨i,s,_,hr⟩ := clip_single (by omega) (by omega) n.size h
  rcases hk with h₁|h₂
  · obtain ⟨x,_,hx,_⟩ := m.endpoints
    have := right_bounds m n s hx
    omega
  have hs := s.stop
  by_cases he : i = v.length
  · obtain ⟨_,hd⟩ := hr he
    exact exclude_endpoint m n s he h₂ hd
  · exact exclude_interior m n s (by omega) h₂

end Hughes.Pattern
