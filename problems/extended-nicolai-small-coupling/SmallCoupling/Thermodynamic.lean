import SmallCoupling.Finite
import Mathlib.Analysis.Subadditive

/-! The thermodynamic limit, its finite-volume error and quartic estimates. -/

noncomputable section
namespace SmallCoupling
open Filter Topology

theorem quasi (g : ℝ) (m n : ℕ) :
    |total g (m+n) - (total g m + total g n)| ≤ seamCost g := by
  by_cases a : m = 0
  · simpa [a,total_zero] using cost_nonneg g
  by_cases b : n = 0
  · simpa [b,total_zero] using cost_nonneg g
  letI : NeZero m := ⟨a⟩
  letI : NeZero n := ⟨b⟩
  exact total_quasi _

theorem sub_up (g : ℝ) : Subadditive (fun n => total g n + seamCost g) := by
  intro m n
  dsimp only
  linarith [(abs_le.mp (quasi g m n)).2]

theorem sub_down (g : ℝ) : Subadditive (fun n => seamCost g - total g n) := by
  intro m n
  dsimp only
  linarith [(abs_le.mp (quasi g m n)).1]

theorem bdd_up (g : ℝ) :
    BddBelow (Set.range fun n : ℕ => (total g n + seamCost g) / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (add_nonneg (total_range g n).1 (cost_nonneg g)) (Nat.cast_nonneg _)

theorem bdd_down (g : ℝ) :
    BddBelow (Set.range fun n : ℕ => (seamCost g - total g n) / n) := by
  refine ⟨-(g^2),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases z : n = 0
  · simpa [z] using sq_nonneg g
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  exact (le_div_iff₀ p).mpr (by nlinarith [(total_range g n).2,cost_nonneg g])

/-- Limiting ground energy per two-site cell. -/
def thermo (g : ℝ) := (sub_up g).lim

theorem boundary_decay (g : ℝ) :
    Tendsto (fun n : ℕ => seamCost g / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem perCell_tendsto (g : ℝ) : Tendsto (perCell g) atTop (𝓝 (thermo g)) := by
  have h := ((sub_up g).tendsto_lim (bdd_up g)).sub (boundary_decay g)
  simpa only [add_div, add_sub_cancel_right, sub_zero, perCell, thermo] using h

theorem down_limit (g : ℝ) : (sub_down g).lim = -thermo g := by
  have h := (boundary_decay g).sub (perCell_tendsto g)
  simp only [zero_sub,perCell,← sub_div] at h
  exact tendsto_nhds_unique ((sub_down g).tendsto_lim (bdd_down g)) h

theorem finite_error (g : ℝ) {n : ℕ} (h : n ≠ 0) :
    |perCell g n - thermo g| ≤ seamCost g / n := by
  have u := (sub_up g).lim_le_div (bdd_up g) h
  have d := (sub_down g).lim_le_div (bdd_down g) h
  rw [← thermo,add_div] at u
  rw [down_limit,sub_div] at d
  rw [abs_le,perCell]
  constructor <;> linarith

theorem thermo_bounds (g : ℝ) :
    g^4 / (10*(|g|+4)^2) ≤ thermo g ∧
      thermo g ≤ min (g^2) (83000000 * g^4) := by
  have t := perCell_tendsto g
  exact ⟨ge_of_tendsto t ((eventually_ge_atTop 2).mono fun _ h => (cell_bounds g h).1),
    le_of_tendsto t ((eventually_ge_atTop 2).mono fun _ h => (cell_bounds g h).2)⟩

theorem thermo_pos {g : ℝ} (h : g ≠ 0) : 0 < thermo g :=
  lt_of_lt_of_le (by positivity) (thermo_bounds g).1

theorem thermo_zero : thermo 0 = 0 := by
  obtain ⟨a,b⟩ := thermo_bounds 0
  norm_num at a b
  exact le_antisymm b a

end SmallCoupling
