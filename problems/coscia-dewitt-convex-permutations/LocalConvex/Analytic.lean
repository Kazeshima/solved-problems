import LocalConvex.Poles
import LocalConvex.Obstruction

/-! No real polynomial differential equation can hold on a right
neighborhood of zero for either of the two generating functions. -/
namespace LocalConvex
noncomputable section
open Filter Topology

theorem analytic_obstruction {k : ℕ} (hk : k ≤ 2) (hk' : 1 ≤ k) :
    ¬ DFinite (F k) := by
  refine not_DFinite (D:=den k) (U:=num k) ?_ ?_ ?_ (fun _ => poles hk hk')
  · intro x hx
    exact den_analytic (by rw [abs_of_pos hx.1]; exact hx.2) _
  · intro x hx
    exact num_analytic (by rw [abs_of_pos hx.1]; exact hx.2) _
  · have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁,h₂] with t ht ht'
    exact ⟨den_ne hk hk' ht.le (by linarith), quotient hk hk' ht.le (by linarith)⟩

end
end LocalConvex
