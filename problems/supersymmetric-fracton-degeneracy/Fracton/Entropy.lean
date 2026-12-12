import Fracton.Bounds

/-! No assumption on aspect ratios. The comparison input is isolated for each lattice. -/

noncomputable section
namespace Fracton
open Filter Topology

variable {X : Type*} {f : Filter X} {G : X → ℝ} {L Y Z t r : X → ℕ}

theorem entropy_limit (hL : Tendsto L f atTop)
    (hr : Tendsto (fun i => (r i : ℝ)/t i) f (𝓝 1)) (hLp : ∀ i, 0 < L i)
    (htp : ∀ i, 0 < t i) (hrt : ∀ i, r i ≤ t i)
    (h : ∀ i, Comparison (G i) (L i) (t i) (r i)) :
    Tendsto (fun i => Real.log (G i) / ((L i : ℝ)*t i)) f (𝓝 (Real.log α)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun i => abs_nonneg _) (fun i =>
    finite_estimate (hLp i) (htp i) (hrt i) (h i)) ?_
  have h₁ := (tendsto_const_nhds (x := Real.log 2)).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).mul_const (Real.log (4/α))
  simpa only [sub_self,zero_mul,add_zero,Function.comp_def] using h₁.add h₂

private theorem ratio_limit (hY : Tendsto Y f atTop) (hp : ∀ i, 0 < Y i) :
    Tendsto (fun i => ((Y i - 1 : ℕ):ℝ) / Y i) f (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hY)
  have e : (fun i => ((Y i - 1 : ℕ):ℝ) / Y i) = (fun i => 1 - (1:ℝ)/Y i) := by
    funext i
    rw [Nat.cast_sub (hp i),Nat.cast_one,sub_div,div_self (by exact_mod_cast (hp i).ne')]
  rw [e]
  simpa only [sub_zero,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem square_limit (hL : Tendsto L f atTop) (hY : Tendsto Y f atTop)
    (hLp : ∀ i, 0 < L i) (hYp : ∀ i, 0 < Y i)
    (h : ∀ i, Comparison (G i) (L i) (Y i) (Y i-1)) :
    Tendsto (fun i => Real.log (G i) / ((L i : ℝ)*Y i)) f (𝓝 (Real.log α)) :=
  entropy_limit hL (ratio_limit hY hYp) hLp hYp (fun _ => Nat.sub_le _ _) h

theorem cubic_limit (hL : Tendsto L f atTop) (hY : Tendsto Y f atTop)
    (hZ : Tendsto Z f atTop) (hLp : ∀ i, 0 < L i) (hYp : ∀ i, 0 < Y i)
    (hZp : ∀ i, 0 < Z i)
    (h : ∀ i, Comparison (G i) (L i) (Y i * Z i) ((Y i-1)*(Z i-1))) :
    Tendsto (fun i => Real.log (G i) / ((L i : ℝ)*↑(Y i * Z i))) f (𝓝 (Real.log α)) := by
  refine entropy_limit (t := fun i => Y i * Z i) (r := fun i => (Y i-1)*(Z i-1)) hL ?_
    hLp (fun i => Nat.mul_pos (hYp i) (hZp i))
      (fun i => Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) h
  simpa only [Nat.cast_mul,div_mul_div_comm,one_mul] using
    (ratio_limit hY hYp).mul (ratio_limit hZ hZp)

end Fracton
