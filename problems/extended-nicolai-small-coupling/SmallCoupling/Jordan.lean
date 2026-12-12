import SmallCoupling.Dirac

/-! The zero of the finite-dimensional pencil has no Jordan chain of length three. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology
open ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def jet (w : V) (g : ℝ) := L.T (L.T w) - g • L.T w + g^2 • w

theorem on_jet {w : V} (h : L.T (L.T (L.T w)) = 0) (g : ℝ) :
    dirac (L.Q g) (L.jet w g) = g^3 • L.X w := by
  rw [L.pencil_apply,jet,map_add L.T,map_sub L.T,h,L.T.map_smul_of_tower,
    L.T.map_smul_of_tower,smul_add,smul_sub,smul_smul,smul_smul]
  rw [show g*g^2 = g^3 by ring, ← pow_two]
  rw [show (0:V) - g • L.T (L.T w) + g^2 • L.T w +
    (g • L.T (L.T w) - g^2 • L.T w + g^3 • w) = g^3 • w by abel,
    L.X.map_smul_of_tower]

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem jet_estimate {w : V} (h : L.T (L.T (L.T w)) = 0) {g : ℝ} (hg : g ≠ 0) :
    n * ‖L.jet w g‖^2 ≤ 10*(|g|+4)^2 * (g^2*‖L.X w‖^2) := by
  obtain ⟨v,hv,d⟩ := (total_spec L g).1
  have a := (L.lower g v hv).trans_eq d
  have b := (mul_le_mul_of_nonneg_right a (sq_nonneg ‖L.jet w g‖)).trans
    ((total_spec L g).lower _)
  rw [← L.identity_energy, L.on_jet h, norm_smul (g^3), mul_pow, Real.norm_eq_abs, sq_abs,
    div_mul_eq_mul_div] at b
  have z := (div_le_iff₀ (by positivity : 0 < 10*(|g|+4)^2)).mp b
  apply le_of_mul_le_mul_left _ (by positivity : 0 < g^4)
  convert z using 1 <;> ring

theorem no_third {w : V} (h : L.T (L.T (L.T w)) = 0) : L.T (L.T w) = 0 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have f : Continuous (fun g : ℝ => n * ‖L.jet w g‖^2) := by
    unfold jet
    fun_prop
  have a : Continuous (fun g : ℝ => 10*(|g|+4)^2 * (g^2*‖L.X w‖^2)) := by fun_prop
  have b : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 := self_mem_nhdsWithin
  have r := le_of_tendsto_of_tendsto
    ((f.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    ((a.tendsto 0).mono_left nhdsWithin_le_nhds) (b.mono fun _ e => L.jet_estimate h e)
  simp only [jet,zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    zero_mul,mul_zero] at r
  by_contra hn
  exact (not_lt.mpr r) (mul_pos p (pow_pos (norm_pos_iff.mpr hn) 2))

end Chain
end SmallCoupling
