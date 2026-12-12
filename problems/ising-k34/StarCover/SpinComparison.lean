import StarCover.Pinned

/-! The transfer theorem for genuine finite spin sums. -/

namespace StarCover
noncomputable section
namespace Ensemble
open Real

variable {α β : Type*} [Fintype α] [Fintype β] {F : Ensemble α} {H : Ensemble β}
variable {p q r θ t : ℝ}

theorem Law.upper {s : ℝ} (h : F.Law H (tan θ) s) (hs : 0 ≤ s)
    (ht : 0 ≤ tan θ) (hlt : 4*θ < π/2)
    (hb : ∀ x, |F.arg (tan θ) (tan θ) x| ≤ 4*θ) :
    F.data.retained (tan θ) ≤ tan (4*θ) :=
  small_response h.base (h.pin 0 ⟨le_rfl,hs⟩ _ ⟨ht,le_rfl⟩ _ ⟨ht,le_rfl⟩).z hlt hb

/-- Input entirely on the reduced models, stated at each of the three
terminals of a distinguished triangle. -/
structure Six (F : Ensemble α) (H : Ensemble β) (p q r θ : ℝ) : Prop where
  i : F.Law H (tan θ) (edge p q r)
  j : F.next.Law H.next (tan θ) (edge q r p)
  k : F.next.next.Law H.next.next (tan θ) (edge r p q)
  small_i : ∀ x, |F.arg (tan θ) (tan θ) x| ≤ 4*θ
  small_j : ∀ x, |F.next.arg (tan θ) (tan θ) x| ≤ 4*θ
  small_k : ∀ x, |F.next.next.arg (tan θ) (tan θ) x| ≤ 4*θ

theorem Six.compare (h : F.Six H p q r θ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hθ : 0 ≤ θ) (hlt : θ < π/2) (ht : 157/800 ≤ tan θ) :
    F.center p q r ≤ H.center p q r := by
  have ha := edge_mem (p := p) hq hr
  have hb := edge_mem (p := q) hr hp
  have hc := edge_mem (p := r) hp hq
  have hn := hθ.trans (le_tan hθ hlt)
  have hcmp : F.data.Triangle H.data (tan θ) (edge p q r) (edge q r p) (edge r p q) := by
    apply View.Triangle.of_uniform hθ hlt
    · exact h.i.complete hn ha.1.le
    · simpa only [data_next] using h.j.complete hn hb.1.le
    · simpa only [data_next] using h.k.complete hn hc.1.le
    intro hm
    exact ⟨h.i.upper ha.1.le hn hm h.small_i, by
      simpa only [data_next] using h.j.upper hb.1.le hn hm h.small_j, by
      simpa only [data_next] using h.k.upper hc.1.le hn hm h.small_k⟩
  rw [center_eq F hp hq hr, center_eq H hp hq hr]
  exact mul_le_mul_of_nonneg_left (hcmp.mono ht ha hb hc) (cube_pos hp hq hr).le

theorem Six.sign (h : F.Six H p q r θ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hθ : 0 ≤ θ) (hlt : θ < π/2) (ht : 157/800 ≤ tan θ)
    (he : F.oneAngle p q r θ = 0) : H.oneAngle p q r θ ≤ 0 := by
  have hh := h.compare hp hq hr hθ hlt ht
  rw [F.oneAngle_eq h.i.base] at he
  rw [H.oneAngle_eq h.i.lift]
  apply mul_nonpos_of_nonneg_of_nonpos h.i.lift.le
  have h0 := (mul_eq_zero.mp he).resolve_left h.i.base.ne'
  have hn := sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)
  linarith only [h0,mul_le_mul_of_nonneg_right hh hn]

end Ensemble
end
end StarCover
