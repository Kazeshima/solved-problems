import NextMoment.Infimum

/-! A test on the first r coefficients and a direct spin-sum comparison. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

variable [Fintype E]

theorem prefix_iff (G : Cover V E I) (P : Parameters E) (r : ℕ) :
    (∀ k ≤ r, G.q P univ k = G.base.q P univ k) ↔
      ∀ U : Finset V, U.card ≤ r → ∀ D, ¬ G.Failed U D := by
  constructor
  · intro he U hu D hd
    obtain ⟨d,h⟩ := exists_first hd
    have hl : d ≤ U.card := le_of_not_gt (fun hs => h.lower hs D hd)
    exact (h.strict P).1.ne (he d (hl.trans hu)).symm
  · intro ho k hk
    rcases G.dichotomy P with he|⟨d,h,_⟩
    · rw [he]
    · apply h.equal P k
      obtain ⟨U,hu,D,hd⟩ := h.witness
      exact lt_of_le_of_lt hk (lt_of_not_ge
        (fun hs => ho U (hu ▸ hs) D ((mem_family univ).mp hd).2))

theorem prefix_plus_two (G : Cover V E I) (P : Parameters E) (r : ℕ)
    (he : ∀ k ≤ r, G.q P univ k = G.base.q P univ k) (k : ℕ) (hk : k ≤ r+2) :
    G.base.q P univ k ≤ G.q P univ k := by
  rcases G.dichotomy P with he'|⟨d,h,_⟩
  · rw [he']
  · have hh : r < d := lt_of_not_ge (fun hs => (h.strict P).1.ne (he d hs).symm)
    exact h.through P (by omega)

def HighFieldCoefficients (G : Cover V E I) (P : Parameters E) (f : ℕ → ℝ) :=
  ∀ d, X^(d+1) ∣ G.signedSum P univ - HighField.expansion f d * G.sumOn P univ univ

theorem spin_comparison (G : Cover V E I) (P : Parameters E)
    {f g : ℕ → ℝ} (hf : G.HighFieldCoefficients P f)
    (hg : G.base.HighFieldCoefficients P g) :
    f = g ∨
    ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ (∀ k < d, f k = g k) ∧ g d < f d ∧
      f 1 * (f d - g d) < f (d+1) - g (d+1) ∧
      g (d+1) < f (d+1) := by
  rw [(G.physical_q P univ f).mp hf,(G.base.physical_q P univ g).mp hg]
  rcases G.dichotomy P with he|⟨d,h,hd,hu,hl,hr,hn⟩
  · exact Or.inl he
  · exact Or.inr ⟨d,hd,hu,hl,hr,h.sharp P,hn⟩

/-- Comparison of the zero-measure expectations of t^(g-1) (t-q₁)^2. -/
theorem GirthGE.centered {g : ℕ} (h : G.GirthGE g) (hg : 1 ≤ g) :
    G.base.q P univ (g+1) - 2 * G.base.q P univ 1 * G.base.q P univ g +
      G.base.q P univ 1 ^ 2 * G.base.q P univ (g-1) ≤
    G.q P univ (g+1) - 2 * G.q P univ 1 * G.q P univ g +
      G.q P univ 1 ^ 2 * G.q P univ (g-1) := by
  have he : G.q P univ 1 = G.base.q P univ 1 :=
    G.girth_two.sparse.equal P (by decide)
  have he' : G.q P univ (g-1) = G.base.q P univ (g-1) :=
    h.sparse.equal P (by omega)
  rw [← he,he']
  linarith only [h.gap P]

theorem GirthGE.equality {g : ℕ} (h : G.GirthGE g) :
    2 * G.q P univ 1 * (G.q P univ g - G.base.q P univ g) =
      G.q P univ (g+1) - G.base.q P univ (g+1) ↔
      ∀ U : Finset V, U.card ≤ g+1 → ∀ D, ¬ G.Failed U D := by
  rw [← prefix_iff]
  constructor
  · intro he k hk
    rcases G.dichotomy P with eq|⟨d,hf,_⟩
    · rw [eq]
    rcases (hf.of_sparse h.sparse).eq_or_lt with rfl|hlt
    · exact False.elim ((hf.twice P (h.all P hf)).ne he)
    · rw [hf.equal P g hlt,sub_self,mul_zero] at he
      have hh := sub_eq_zero.mp he.symm
      by_cases he' : k = g+1
      · rwa [he']
      · exact hf.equal P k (by omega)
  · intro he
    rw [he g (by omega),he (g+1) le_rfl,sub_self,mul_zero,sub_self]

end Cover
end
end NextMoment
