import NextMoment.Specialize

/-! Univariate sums grouped by rooted supports of consecutive sizes. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {m : V →₀ ℕ} {a u v : V} {U T : Finset V}

variable {d n : ℕ}

def regions (a : V) (n : ℕ) := (univ.powersetCard n).filter (a ∈ ·)

theorem mem_regions : U ∈ regions a n ↔ U.card = n ∧ a ∈ U := by
  simp [regions,mem_powersetCard]

def singles (a : V) (n : ℕ) := (regions a n).image (key a)

theorem singles_spec : m ∈ singles a n ↔
    m.degree + 1 = n ∧ (footprint a m).card = n := by
  constructor
  · intro hm
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hc,ha⟩ := mem_regions.mp hu
    exact ⟨(key_degree ha).trans hc,by rw [key_footprint ha,hc]⟩
  · rintro ⟨he,hc⟩
    exact mem_image.mpr ⟨_,mem_regions.mpr ⟨hc,mem_insert_self ..⟩,
      (footprint_eq_key (hc.trans he.symm)).symm⟩

theorem single_sum (a : V) (n : ℕ) (f : (V →₀ ℕ) → ℝ) :
    (∑ m ∈ singles a n, f m) = ∑ U ∈ regions a n, f (key a U) := by
  apply sum_image
  intro U hu T ht he
  have hh := congrArg (footprint a) he
  rwa [key_footprint (mem_regions.mp hu).2,key_footprint (mem_regions.mp ht).2] at hh

def doubles (a : V) (n : ℕ) :=
  ((regions a n).sigma (fun U => U)).image (fun z => repeated a z.1 z.2)

theorem doubles_spec : m ∈ doubles a n ↔
    m.degree = n ∧ (footprint a m).card = n := by
  constructor
  · intro hm
    obtain ⟨⟨U,v⟩,hz,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    obtain ⟨hc,ha⟩ := mem_regions.mp hu
    exact ⟨(repeated_degree ha).trans hc,by rw [repeated_footprint ha hv,hc]⟩
  · rintro ⟨he,hc⟩
    obtain ⟨v,hv,hh⟩ := footprint_eq_repeated (hc.trans he.symm)
    exact mem_image.mpr ⟨⟨_,v⟩,mem_sigma.mpr ⟨mem_regions.mpr ⟨hc,mem_insert_self ..⟩,hv⟩,hh.symm⟩

theorem double_sum (a : V) (n : ℕ) (f : (V →₀ ℕ) → ℝ) :
    (∑ m ∈ doubles a n, f m) =
      ∑ U ∈ regions a n, ∑ v ∈ U, f (repeated a U v) := by
  rw [sum_sigma']
  apply sum_image
  rintro ⟨U,u⟩ hu ⟨T,v⟩ hv he
  obtain ⟨hU,h₁⟩ := mem_sigma.mp hu
  obtain ⟨hT,h₂⟩ := mem_sigma.mp hv
  obtain ⟨hs,he'⟩ := repeated_inj (mem_regions.mp hU).2 h₁ (mem_regions.mp hT).2 h₂ he
  change U = T at hs
  change u = v at he'
  rw [hs,he']

theorem layers_disjoint (a : V) (n : ℕ) : Disjoint (singles a (n+1)) (doubles a n) := by
  apply disjoint_left.mpr
  intro m hm hn
  have he := (singles_spec.mp hm).2
  have he' := (doubles_spec.mp hn).2
  omega

end
end NextMoment
