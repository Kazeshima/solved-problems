import DegreeSpectrum.Construction
import DegreeSpectrum.Protection

/-!
For finite spectra we can fix the entire inserted word and give all
bases the same length. All the component spectra are then identical.
The number of ones in an output identifies its level r uniquely.
-/

namespace DegreeSpectrum.Homogeneous

def width (m : Nat) := (2*m)*(m+1)

/-- The target at level r has m+r+1 coordinates, all at least m.
Its first coordinate absorbs the padding for the common word length. -/
def point (m r : Nat) : List Nat :=
  (m + (width m - (m+r)*(m+1))) :: List.replicate (m+r) m

def Level (m r : Nat) (xs : List Nat) : Prop :=
  xs.length = m+r+1 ∧ xs.sum + m = (point m r).sum ∧
  (Over xs (point m r) ∨ Raise m r xs (point m r))

def BasesAt (S : Degrees) (m : Nat) (v : Word) : Prop :=
  ∃ r, S r ∧ Level m r (gaps v)

variable {S : Degrees} {m r t : Nat} {xs : List Nat} {v w : Word}

@[simp] theorem point_length (m r : Nat) : (point m r).length = m+r+1 := by
  simp [point]

theorem point_nonempty (m r : Nat) : point m r ≠ [] := by
  simp [point]

theorem point_large (m r : Nat) (a : Nat) (ha : a ∈ point m r) : m ≤ a := by
  rcases List.mem_cons.mp ha with he | he
  · rw [he]; omega
  · have := (List.mem_replicate.mp he).2
    omega

theorem point_balance (hr : r ≤ m) : (point m r).sum + (m+r) = m + width m := by
  have he : (m+r)*(m+1) ≤ width m :=
    Nat.mul_le_mul_right (m+1) (show m+r ≤ 2*m by omega)
  simp only [point, List.sum_cons, List.sum_replicate_nat]
  rw [Nat.mul_succ] at he ⊢
  omega

theorem dimensions (hmax : ∀ n, S n → n ≤ m) (hv : BasesAt S m v) :
    v.length = width m ∧ ∃ r, S r ∧ v.count true = m+r := by
  obtain ⟨r, hr, hl, hs, _⟩ := hv
  have h := point_balance (hmax r hr)
  have he := gaps_size v
  have hlen := gaps_length v
  exact ⟨by omega, r, hr, by omega⟩

theorem component (hm : 0 < m) (hv : BasesAt S m v) (k : Nat) :
    Spectrum (Single (zeros m)) (Single v) k ↔ 0 < k ∧ k ≤ m := by
  obtain ⟨r, _, hl, _⟩ := hv
  rw [gaps_length] at hl
  rw [singleton_spectrum hm]
  omega

private theorem from_level (hr : S r) (h : Level m r xs) (g : Raise m t xs (gaps w)) :
    Stage (Single (zeros m)) (BasesAt S m) t w := by
  have hn : xs ≠ [] := by
    intro he
    have := h.1
    rw [he] at this
    simp at this
  refine ⟨zeros m, render xs, rfl, ⟨r, hr, ?_⟩, ?_⟩
  · rwa [gaps_render hn]
  · simpa only [render_gaps] using g.realize

/-- All representations of the target have the same least cost r.
A coordinate excess rules out a base. The other allowed bases have
exactly r changed coordinates, by definition. -/
theorem point_exact (hr : S r) (hp : 0 < r) (hm : r ≤ m) :
    Exact (Single (zeros m)) (BasesAt S m) (render (point m r)) r := by
  obtain ⟨xs, g⟩ := choose_predecessor hp hm
    (by rw [point_length m r]; omega) (point_large m r)
  refine ⟨hp, ?_, ?_⟩
  · have h : Level m r xs :=
      ⟨g.length.symm.trans (point_length m r), g.total.symm, .inr g⟩
    exact from_level hr h (by rwa [gaps_render (point_nonempty m r)])
  · rintro j _ ⟨u, v, hu, ⟨s, _, hl, _, hb⟩, hi⟩
    obtain ⟨t, ht, f⟩ := hi.gapCost (show u = zeros m from hu)
    rw [gaps_render (point_nonempty m r)] at f
    have hlen := f.length
    rw [point_length] at hlen
    have he : s = r := by omega
    subst s
    have hc := f.unique (hb.resolve_left f.not_over)
    omega

theorem homogeneous_spectrum (hs : Positive S) (h1 : S 1) (hmax : ∀ n, S n → n ≤ m)
    (k : Nat) : Spectrum (Single (zeros m)) (BasesAt S m) k ↔ S k := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, v, hu, ⟨r, hr, hl, hsum, _⟩, hi⟩ := hw.2.1
    have hp := hs r hr
    have hm := hmax r hr
    obtain ⟨_, _, g⟩ := hi.gapCost (show u = zeros m from hu)
    have hl' : (gaps w).length = (point m r).length :=
      g.length.trans (hl.trans (point_length m r).symm)
    have hs' := g.total.trans hsum
    by_cases he : gaps w = point m r
    · have h := point_exact hr hp hm
      rw [← he, render_gaps] at h
      rwa [exact_unique hw h]
    · obtain ⟨xs, f, ho⟩ := protect (show 0 < m by omega) hl' hs'
        (by rw [point_length]; omega) (point_large m r) he
      have hx : Level m r xs := ⟨f.length.symm.trans (g.length.trans hl),
        f.total.symm.trans hs', .inl ho⟩
      rwa [exact_unique hw (stage_one (from_level hr hx f))]
  · exact fun hk => ⟨_, point_exact hk (hs k hk) (hmax k hk)⟩

/-- Quantitative realization with a single inserted word. Here m is
the largest prescribed degree. The base language is finite, each base
has length 2m(m+1), and every component spectrum is the same interval. -/
theorem realization (hs : Positive S) (h1 : S 1) (hm : S m) (hmax : ∀ n, S n → n ≤ m) :
    ∃ B, Finite B ∧ NonemptyWords B ∧
      (∀ v, B v → v.length = (2*m)*(m+1) ∧ ∃ r, S r ∧ v.count true = m+r) ∧
      (∀ v, B v → ∀ k, Spectrum (Single (zeros m)) (Single v) k ↔ 0 < k ∧ k ≤ m) ∧
      ∀ k, Spectrum (Single (zeros m)) B k ↔ S k := by
  have hp := hs m hm
  refine ⟨BasesAt S m, finite_words (width m) ?_, ?_, fun _ hv => dimensions hmax hv,
    fun _ hv => component hp hv, homogeneous_spectrum hs h1 hmax⟩
  · exact fun _ hv => Nat.le_of_eq (dimensions hmax hv).1
  · intro v hv he
    obtain ⟨_, r, _, hc⟩ := dimensions hmax hv
    rw [he, List.count_nil] at hc
    omega

end DegreeSpectrum.Homogeneous
