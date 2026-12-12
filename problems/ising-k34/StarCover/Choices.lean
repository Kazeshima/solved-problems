import StarCover.Packets

/-!
Closed parametrization of the usable tests. A high test is obtained by
the intermediate value theorem. Its root need not be unique. At the
transition the low test agrees with the high test at v = t.
-/

namespace StarCover
noncomputable section
open Set
abbrev Knob (t : ℝ) := Icc (0:ℝ) t

namespace Row
variable {t z : ℝ} {p q r : Port} (A : Row t z p q r) {d h : ℝ}

def endPoint : Knob t := ⟨t,A.tp.le,le_rfl⟩

def Allowed (d h : ℝ) (v : Knob t) : Prop :=
  (d*A.ω ≤ h ∧ d * A.m v * (A.s+(v:ℝ)^2) = h * (v*(1-A.s))) ∨
    (h ≤ d*A.ω ∧ (v:ℝ) = t)

/-- The last factor is only used when the low regime is present, in
which case ω > h ≥ 2 > n₀ e₀ and all denominators are nonzero. -/
def value (d h : ℝ) (v : Knob t) :=
  h/A.m v + max (d*A.ω-h) 0 * ((A.e₀ - A.n₀*A.e₀/A.m t)/(A.ω - A.n₀*A.e₀))

theorem end_eq {u : ℝ} (he : u*A.ω = h) :
    u*A.m t*(A.s+t^2) = h*(t*(1-A.s)) := by
  unfold ω τ width at he
  rw [← mul_assoc, ← mul_div_assoc, div_eq_iff (mul_pos A.tp (sub_pos.mpr A.sl)).ne'] at he
  exact he

theorem end_allowed (he : d*A.ω = h) : A.Allowed d h A.endPoint :=
  Or.inl ⟨he.le,A.end_eq he⟩

theorem allowed_exists (hd : 0 < d) (h : ℝ) :
    ∃ v, A.Allowed d h v := by
  rcases le_total h (d*A.ω) with hl | hh
  · exact ⟨A.endPoint, Or.inr ⟨hl, rfl⟩⟩
  let f (v : ℝ) := d*A.m v*(A.s+v^2)-h*(v*(1-A.s))
  have hc : ContinuousOn f (Icc 0 t) := by
    exact ((continuousOn_const.mul A.cont).mul
      (continuousOn_const.add (continuousOn_id.pow 2))).sub
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))
  have h0 : 0 ≤ f 0 := by
    simpa [f] using (mul_pos (mul_pos hd (A.mp (show (0:ℝ) ∈ Icc 0 t from
      ⟨le_rfl,A.tp.le⟩))) A.sp).le
  have ht : f t ≤ 0 := by
    unfold ω τ width at hh
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (mul_pos A.tp (sub_pos.mpr A.sl))] at hh
    exact sub_nonpos.mpr hh
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' A.tp.le hc (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨ht,h0⟩)
  exact ⟨⟨v,hv⟩, Or.inl ⟨hh,sub_eq_zero.mp he⟩⟩

theorem value_high {v : Knob t} (hh : d*A.ω ≤ h) :
    A.value d h v = h/A.m v := by
  simp [value, max_eq_right (sub_nonpos.mpr hh)]

theorem high_eq {v : Knob t} (hw : A.Allowed d h v) (hh : d*A.ω ≤ h) :
    d*A.m v*(A.s+(v:ℝ)^2) = h*((v:ℝ)*(1-A.s)) := by
  rcases hw with a|⟨b,hv⟩
  · exact a.2
  rw [hv]
  exact A.end_eq (le_antisymm hh b)

theorem low_eq {v : Knob t} (hh : h < A.ω) (hg : 2 ≤ h) (hv : (v:ℝ) = t) :
    A.value 1 h v = mix ((h-A.n₀*A.e₀)/(A.ω-A.n₀*A.e₀)) A.e₀ A.τ := by
  have ha := A.mt.ne'
  have hb : A.ω - A.n₀*A.e₀ ≠ 0 := (sub_pos.mpr (A.small.trans_le hg |>.trans hh)).ne'
  unfold value mix
  rw [one_mul, hv, max_eq_left (sub_nonneg.mpr hh.le)]
  field_simp
  unfold ω
  ring

theorem offers_of_allowed {v : Knob t} (hd : 0 < d) (hg : 2 ≤ h)
    (hr : h < d*A.ω → d = 1) (hw : A.Allowed d h v) : A.Offers d h (A.value d h v) := by
  rcases le_or_gt (d*A.ω) h with hh|hl
  · have H := A.high_eq hw hh
    have hv : (0:ℝ) < v := by
      rcases v.property.1.eq_or_lt with he|ha
      · rw [← he] at H
        have h0 := mul_pos (mul_pos hd (A.mp (show (0:ℝ) ∈ Icc 0 t from
          ⟨le_rfl,A.tp.le⟩))) A.sp
        simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, zero_mul, mul_zero] at H
        exact (h0.ne' H).elim
      exact ha
    rw [A.value_high hh]
    exact ⟨_,_,A.high_ready hd ⟨hv,v.property.2⟩ H hh⟩
  have he := hr hl
  subst d
  rw [one_mul] at hl
  have hv : (v:ℝ) = t := hw.resolve_left (by rw [one_mul]; exact fun a => hl.not_le a.1) |>.2
  have hb := A.small.trans_le hg
  have hc := sub_pos.mpr (hb.trans hl)
  let u := (h-A.n₀*A.e₀)/(A.ω-A.n₀*A.e₀)
  have hp : 0 ≤ u := (div_pos (sub_pos.mpr hb) hc).le
  have hq : u ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hl.le _) hc.le
  have hu : h = mix u (A.n₀*A.e₀) A.ω := by
    have hi : u*(A.ω-A.n₀*A.e₀) = h-A.n₀*A.e₀ := div_mul_cancel₀ _ hc.ne'
    unfold mix
    linarith only [hi]
  rw [A.low_eq hl hg hv]
  exact ⟨_,_,A.low_ready hp hq hu hg hl⟩

end Row
end
end StarCover
