import FiniteCoupling.Bernstein

/-! The two explicit small-coupling trial polynomials and the recursive
negative-direction certificate for a segment of the affine pencil. -/

noncomputable section
namespace FiniteCoupling.Certificate

theorem trial_four {g : ℝ} (hg : 0 < g) :
    -480*g^4 - 992*g^6 - 2336*g^8 < 0 := by
  have hp : 0 < 480*g^4 + 992*g^6 + 2336*g^8 := by positivity
  linarith

theorem trial_five {g : ℝ} (hg : 0 < g) :
    -6480*g^4 + 28725*g^6 - 120900*g^8 < 0 := by
  have hp : 0 < 6480 - 28725*g^2 + 120900*g^4 := by
    nlinarith [sq_nonneg (241800*g^2-28725)]
  have he := mul_pos (show 0 < g^4 by positivity) hp
  linarith

variable {V : Type} {L R : V → ℝ}

/-- The two endpoint scales are independent because a positive combination
can absorb them. -/
def NegativePath (L R : V → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b → ∃ x, a*L x + b*R x < 0

theorem leaf {x : V} (hl : L x < 0) (hr : R x < 0) : NegativePath L R := by
  intro a b ha hb h
  refine ⟨x,?_⟩
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hr
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg he hl)
      (mul_nonpos_of_nonneg_of_nonpos hb hr.le)

theorem bisect
    (hl : NegativePath (fun x => 2*L x) (fun x => L x + R x))
    (hr : NegativePath (fun x => L x + R x) (fun x => 2*R x)) :
    NegativePath L R := by
  intro a b ha hb h
  rcases le_total b a with hba|hab
  · obtain ⟨x,hx⟩ := hl (a-b) (2*b) (by linarith) (by linarith) (by linarith)
    dsimp only at hx
    exact ⟨x,by linarith⟩
  · obtain ⟨x,hx⟩ := hr (2*a) (b-a) (by linarith) (by linarith) (by linarith)
    dsimp only at hx
    exact ⟨x,by linarith⟩

theorem affine {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : NegativePath (fun x => s*L x) (fun x => t*R x))
    {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) : ∃ x, (1-u)*L x + u*R x < 0 := by
  have hb : 0 < (1-u)*t + u*s := by
    rcases hu.eq_or_lt with he|he
    · simpa [← he] using ht
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) ht.le) (mul_pos he hs)
  obtain ⟨x,hx⟩ := h ((1-u)*t) (u*s) (mul_nonneg (sub_nonneg.mpr hv) ht.le)
    (mul_nonneg hu hs.le) hb
  dsimp only at hx
  refine ⟨x,neg_of_mul_neg_left ?_ (mul_pos hs ht).le⟩
  linarith only [hx]

end FiniteCoupling.Certificate
