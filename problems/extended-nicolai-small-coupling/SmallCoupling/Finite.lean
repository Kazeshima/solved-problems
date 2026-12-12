import SmallCoupling.Cost
import SmallCoupling.Fock

/-! A canonical ground-energy sequence and its finite-volume estimates. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


/-- A chosen representation of the conventional full dimension. -/
def frame (n : ℕ) [NeZero n] : Fock.Full (ZMod n ⊕ ZMod n) :=
  Classical.choice (Fock.Full.exists_full _)

def level (g : ℝ) (n : ℕ) [NeZero n] : ℝ :=
  Classical.choose (ground_exists ((frame n).chain.Q g))

/-- Extensive ground energy. Set the unused term at zero equal to zero. -/
def total (g : ℝ) (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    level g n

def perCell (g : ℝ) (n : ℕ) := total g n / (n:ℝ)

theorem total_zero (g : ℝ) : total g 0 = 0 := by simp [total]

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem total_canonical (g : ℝ) :
    Ground ((frame n).chain.Q g) (total g n) := by
  rw [total,dif_neg (NeZero.ne _)]
  exact Classical.choose_spec (ground_exists ((frame n).chain.Q g))

theorem total_spec [FiniteDimensional ℂ V] [Nontrivial V] (L : Chain n V) (g : ℝ) :
    Ground (L.Q g) (total g n) := by
  obtain ⟨e,h⟩ := ground_exists (L.Q g)
  rw [← L.same_ground (frame n).chain h (total_canonical g)]
  exact h

theorem physical_spec [FiniteDimensional ℂ V] [Nontrivial V] (P : Chain n V) (g : ℝ) :
    Ground (P.physical g) (total g n) := by
  rw [P.physical_eq]
  exact total_spec _ _

theorem total_quasi (g : ℝ) :
    |total g (m+n) - (total g m + total g n)| ≤ seamCost g := by
  let L := (frame (m+n)).chain
  exact L.quasiadd (total_canonical _) (total_spec _ _) (total_spec _ _)

theorem total_range (g : ℝ) (n : ℕ) :
    0 ≤ total g n ∧ total g n ≤ n * g^2 := by
  by_cases z : n = 0
  · simp [z,total_zero]
  letI : NeZero n := ⟨z⟩
  exact ⟨(total_canonical g).nonneg,(frame n).chain.quadratic (total_canonical g)⟩

theorem cell_bounds (g : ℝ) {n : ℕ} (h : 2 ≤ n) :
    g^4 / (10*(|g|+4)^2) ≤ perCell g n ∧
      perCell g n ≤ min (g^2) (83000000 * g^4) := by
  letI : NeZero n := ⟨by omega⟩
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨a,b⟩ := (frame n).chain.quartic h g _ (total_canonical g)
  rw [perCell,le_div_iff₀ p,le_min_iff,div_le_iff₀ p,div_le_iff₀ p]
  refine ⟨?_,(total_range g n).2.trans_eq (by ring),
    b.trans_eq (by ring)⟩
  convert a using 1
  ring

end SmallCoupling
