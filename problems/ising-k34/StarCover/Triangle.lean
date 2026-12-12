import StarCover.Reduction

/-! No change in the sign of the central response comparison. -/

namespace StarCover
noncomputable section
namespace View

/-- Linear plus cubic contribution to M at the eliminated vertex.
The positive overall cubic coefficient will be restored later. -/
def central (F : View) (a b c : ℝ) :=
  ratio a*F.i.first + ratio b*F.j.first + ratio c*F.k.first - F.cubic

structure Triangle (F H : View) (t a b c : ℝ) : Prop where
  i : F.Compared H t a
  j : F.next.Compared H.next t b
  k : F.next.next.Compared H.next.next t c
  upper : 8*t^2 < 1 → t*F.retained t < 2 ∧ t*F.next.retained t < 2 ∧
    t*F.next.next.retained t < 2

variable {F H : View} {t a b c : ℝ}

theorem Triangle.mono (h : F.Triangle H t a b c)
    (ht : 157/800 ≤ t) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    F.central a b c ≤ H.central a b c := by
  have hi := h.i.plain.plain
  have hj := h.j.plain.plain
  have hk := h.k.plain.plain
  obtain ⟨A,rfl⟩ := h.i.row hi hj hk ht ha.1 ha.2 (fun r => (h.upper r).1)
  obtain ⟨B,rfl⟩ := h.j.row hj hk hi ht hb.1 hb.2 (fun r => (h.upper r).2.1)
  obtain ⟨C,rfl⟩ := h.k.row hk hi hj ht hc.1 hc.2 (fun r => (h.upper r).2.2)
  have he := balancing A B C
  simp only [slot,next] at he
  unfold central
  linarith only [he]

/-- At four surviving sites the phase bound suffices. -/
theorem Triangle.of_uniform {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < Real.pi/2)
    (ha : F.Compared H (Real.tan θ) a)
    (hb : F.next.Compared H.next (Real.tan θ) b)
    (hc : F.next.next.Compared H.next.next (Real.tan θ) c)
    (upper : 4*θ < Real.pi/2 →
      F.retained (Real.tan θ) ≤ Real.tan (4*θ) ∧
      F.next.retained (Real.tan θ) ≤ Real.tan (4*θ) ∧
      F.next.next.retained (Real.tan θ) ≤ Real.tan (4*θ)) :
    F.Triangle H (Real.tan θ) a b c := by
  refine ⟨ha,hb,hc,?_⟩
  intro h
  obtain ⟨hi,hj,hk⟩ := upper (angle_small hθ hlt h)
  have hn := hθ.trans (Real.le_tan hθ hlt)
  exact ⟨(mul_le_mul_of_nonneg_left hi hn).trans_lt (four_tan h),
    (mul_le_mul_of_nonneg_left hj hn).trans_lt (four_tan h),
    (mul_le_mul_of_nonneg_left hk hn).trans_lt (four_tan h)⟩

end View
end
end StarCover
