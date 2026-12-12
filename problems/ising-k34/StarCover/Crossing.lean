import StarCover.Choices

/-! No continuous choice of a particular root is needed. The two closed
sets of parameters admitting opposite signs must meet. At the common
parameter one can interpolate the packets, without interpolating roots. -/

namespace StarCover
noncomputable section
open Set

theorem crossing {K : Type*} [TopologicalSpace K] [CompactSpace K] {a b : ℝ}
    (P : ℝ → K → Prop) (f : ℝ → K → ℝ)
    (hc : IsClosed {y : ℝ × K | P y.1 y.2})
    (hf : Continuous (fun y : ℝ × K => f y.1 y.2))
    (hne : ∀ x ∈ Icc a b, ∃ u, P x u)
    (hab : a ≤ b) (ha : ∃ u, P a u ∧ 0 ≤ f a u) (hb : ∃ v, P b v ∧ f b v ≤ 0) :
    ∃ x ∈ Icc a b, ∃ u v, P x u ∧ P x v ∧ 0 ≤ f x u ∧ f x v ≤ 0 := by
  let R := {y : ℝ × K | P y.1 y.2 ∧ 0 ≤ f y.1 y.2}
  let L := {y : ℝ × K | P y.1 y.2 ∧ f y.1 y.2 ≤ 0}
  have hr : IsClosed R := hc.inter (isClosed_le continuous_const hf)
  have hl : IsClosed L := hc.inter (isClosed_le hf continuous_const)
  have hall : Icc a b ⊆ Prod.fst '' R ∪ Prod.fst '' L := by
    intro x hx
    obtain ⟨u,hu⟩ := hne x hx
    rcases le_total 0 (f x u) with hp|hn
    · exact Or.inl ⟨(x,u),⟨hu,hp⟩,rfl⟩
    · exact Or.inr ⟨(x,u),⟨hu,hn⟩,rfl⟩
  obtain ⟨u,hpu,hfu⟩ := ha
  obtain ⟨v,hpv,hfv⟩ := hb
  obtain ⟨x,hx,⟨⟨c,w⟩,⟨hp,hf₁⟩,hcx⟩,⟨⟨d,y⟩,⟨hq,hf₂⟩,hdx⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (isClosedMap_fst_of_compactSpace _ hr) (isClosedMap_fst_of_compactSpace _ hl) hall
      ⟨a,⟨le_rfl,hab⟩,⟨(a,u),⟨hpu,hfu⟩,rfl⟩⟩
      ⟨b,⟨hab,le_rfl⟩,⟨(b,v),⟨hpv,hfv⟩,rfl⟩⟩
  change c = x at hcx
  change d = x at hdx
  subst c d
  exact ⟨x,hx,w,y,hp,hq,hf₁,hf₂⟩

theorem mix_zero {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    ∃ u ∈ Icc (0:ℝ) 1, mix u a b = 0 := by
  have hc : Continuous (fun u => mix u a b) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  apply intermediate_value_Icc' zero_le_one hc.continuousOn
  simp [mix, hb, ha]

namespace Row
variable {t z : ℝ} {p q r : Port} (A : Row t z p q r)
variable {D : Type*} [TopologicalSpace D] {d h : D → ℝ} {v : D → Knob t}

theorem continuous_m (hv : Continuous v) : Continuous fun x => A.m (v x) :=
  A.cont.restrict.comp hv

theorem closed_allowed (hd : Continuous d) (hh : Continuous h) (hv : Continuous v) :
    IsClosed {x | A.Allowed (d x) (h x) (v x)} := by
  have hc : Continuous (fun x => (v x : ℝ)) := continuous_subtype_val.comp hv
  have hm := A.continuous_m hv
  have hw : Continuous (fun x => d x * A.ω) := hd.mul continuous_const
  exact ((isClosed_le hw hh).inter
    (isClosed_eq ((hd.mul hm).mul (continuous_const.add (hc.pow 2)))
      (hh.mul (hc.mul continuous_const)))).union
    ((isClosed_le hh hw).inter (isClosed_eq hc continuous_const))

theorem continuous_value (hd : Continuous d) (hh : Continuous h) (hv : Continuous v) :
    Continuous (fun x => A.value (d x) (h x) (v x)) := by
  have hg := hh.div (A.continuous_m hv) (fun x => (A.mp (v x).property).ne')
  exact hg.add ((((hd.mul continuous_const).sub hh).max continuous_const).mul continuous_const)

end Row
end
end StarCover
