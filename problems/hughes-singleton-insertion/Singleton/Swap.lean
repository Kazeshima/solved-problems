import Singleton.Cyclic

/-!
# Redistributing the first two phase lengths

After relabeling and the 1L exchange the first two phase lengths swap.
In fact no redistribution keeping both lengths at least p and keeping
their sum can give a contiguous insertion.
-/

namespace Hughes.Pattern

variable {α : Type} {u v w u' v' z : List α} {f : Nat → Option α}
  {p q H J K D A C i x : Nat} (m : Pattern u v w f p q H J K D)
  (n : Pattern u' v' z f p q A J C D) (sum : A+C = H+K)
include m n sum

theorem single_bounds (s : Split u v z i i u.length) (hx : Defect f p q x) :
    i ≤ A+x ∧ A+C+x < i+u.length := by
  have hm := m.shape
  have hg := n.shape
  have hn := m.border x hx
  have h₁ := m.touch s (n.left_break hx) (by omega)
  have h₂ := m.touch s (n.right_break hx) (by omega)
  omega

theorem shift_defect (s : Split u v z i i u.length) (hi : 0 < i)
    (hj : i < v.length) (hx : Defect f p q x) :
    ∃ t, Defect f p q t ∧ i+t = K+x := by
  have hm := m.shape
  have hg := n.shape
  have hn := m.border x hx
  have he := single_bounds m n sum s hx
  let r := A+C-p+x-i
  have hr : r = A+C-p+x-i := rfl
  have h : Break u p r := by
    intro ht
    apply n.mid_break hx
    rw [show A+C-p+x = i+r by omega,Nat.add_assoc,
      s.first hi hj r (by omega),s.first hi hj (r+p) (by omega),ht]
  obtain ⟨t,ht,he'⟩ := m.break_position h (by omega)
  exact ⟨t,ht,by omega⟩

theorem swapped_no_one (L R : List α) (hz : z.length = u.length+v.length) :
    ¬ Insert 1 u (L++v++R) (L++z++R) := by
  intro h
  have hm := m.shape
  have hg := n.shape
  obtain ⟨i,s,hrot,hend⟩ := clip_single (by omega) (by omega) hz h
  obtain ⟨a,b,ha,hb,ext⟩ := m.endpoints
  have he := single_bounds m n sum s ha
  have hn := m.border a ha
  by_cases hi : i = 0
  · obtain ⟨d,hd⟩ := hrot hi
    have hh := n.mid_break ha
    rw [show A+C-p+a = A-p+a+C by omega] at hh
    exact m.no_far_pair (a:=0) (d:=d) (by simpa only [Nat.zero_add] using hd)
      (by omega) (by omega) (by omega) (n.left_break ha) hh
  have hs := s.stop
  by_cases hj : i = v.length
  · obtain ⟨d,hd⟩ := hend hj
    have hh := n.right_break ha
    rw [show A+C+D-p+a = A+C-p+a+D by omega] at hh
    exact m.no_far_pair hd (by omega) (by omega) (by omega) (n.mid_break ha) hh
  obtain ⟨t,ht,et⟩ := shift_defect m n sum s (by omega) (by omega) ha
  obtain ⟨r,hr,er⟩ := shift_defect m n sum s (by omega) (by omega) hb
  have hl := ext t ht
  have hu := ext r hr
  have hK : i = K := by omega
  have h' := s.first (by omega) (by omega) (H-p+a) (by omega)
  rw [n.band₂ _ (by omega) (by omega),m.left _ (by omega),
    show q+(i+(H-p+a)) = K+H-p+(q+a) by omega,
    (m.sK.add m.sH).sub m.sp (by omega),m.sH.sub m.sp (by omega)] at h'
  exact ha.2 h'

end Hughes.Pattern
