import Finch.Density

namespace Finch

noncomputable section

open Filter Topology

/-- Simultaneous accumulation, with a common sequence of stages. -/
def Joint (x y : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, |scaled T n - x| < ε ∧ |scaled U n - y| < ε

theorem Joint.bounds {x y : ℝ} (h : Joint x y) :
    x ∈ Set.Icc ((2/3)*digitalMin) (2/3) ∧ y = 2*x := by
  have he : ∀ ε : ℝ, 0 < ε →
      (2/3)*digitalMin ≤ x+2*ε ∧ x ≤ 2/3+2*ε ∧ |y-2*x| ≤ 4*ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (((Metric.tendsto_nhds.mp T_limit ε hε).and
        (Metric.tendsto_nhds.mp difference_limit ε hε)).and (eventually_ge_atTop 1))
    obtain ⟨n,hn,ht,hu⟩ := h ε hε N
    obtain ⟨⟨ha,hb⟩,ho⟩ := hN n hn
    simp only [Real.dist_eq,sub_zero,abs_lt] at ha hb ht hu
    have hl := digitalMin_le ho
    have hi := scaled_upper ho
    rw [abs_le]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  constructor
  · constructor
    · by_contra! h'
      linarith [(he (((2/3)*digitalMin-x)/3) (by linarith)).1]
    · by_contra! h'
      linarith [(he ((x-2/3)/3) (by linarith)).2.1]
  · by_contra h'
    have hp := abs_pos.mpr (sub_ne_zero.mpr h')
    linarith [(he (|y-2*x|/5) (by positivity)).2.2]

theorem joint_iff {x y : ℝ} :
    Joint x y ↔ x ∈ Set.Icc ((2/3)*digitalMin) (2/3) ∧ y = 2*x := by
  refine ⟨Joint.bounds,?_⟩
  rintro ⟨⟨hl,hu⟩,rfl⟩ ε hε N
  have hh : (3/2)*x ∈ Set.Icc digitalMin 1 := ⟨by linarith,by linarith⟩
  obtain ⟨m,hm,he⟩ := dense hh (show 0 < ε/4 by positivity)
  have ht := Metric.tendsto_nhds.mp (sample_limit T_limit hm) (ε/2) (by positivity)
  have hv := Metric.tendsto_nhds.mp (sample_limit U_limit hm) (ε/2) (by positivity)
  obtain ⟨k,⟨h₁,h₂⟩,hk⟩ := ((ht.and hv).and (eventually_ge_atTop N)).exists
  have hn := hk.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))
  simp only [Real.dist_eq,abs_lt] at he h₁ h₂
  refine ⟨2^k*m,hn,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end
end Finch
