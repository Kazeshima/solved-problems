import StarCover.FirstZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
The explicit fibre restoration bound can be applied before the first
zero. At the comparison time in Watanabe's Lemma 11.16 the angle is
at least π/16, still within range of the balancing inequality.
-/

namespace StarCover
noncomputable section
namespace K34
open Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Parameters) (D : Wiring ι)

def response (θ : ℝ) (d : ι) :=
  (reduced P D θ d).center P.p P.q P.r

def profile (θ : ℝ) := response P base θ ()

theorem tanh_abs (x : ℝ) : |tanh x| ≤ 1 := by
  have hc := cosh_pos x
  rw [tanh_eq_sinh_div_cosh,abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
  apply le_of_sq_le_sq _ hc.le
  rw [sq_abs,sinh_sq]
  linarith

variable {P D} {θ b : ℝ}

theorem profile_le (ht : 0 ≤ θ) (hlt : 6*θ < π/2)
    (hz : 0 < (reduced P base θ ()).Z) : profile P θ ≤ tan (6*θ) := by
  let F := reduced P base θ ()
  exact phase_bound hlt F.w F.phase (fun x => tanh (P.p*F.i x+P.q*F.j x+P.r*F.k x))
    (fun x => (F.pos x).le) (fun x => load_bounds P x ht) (fun x => tanh_abs _) hz

theorem time_floor (ht : 0 ≤ θ) (hlt : θ < π/2)
    (hz : 0 < (reduced P base θ ()).Z) (hb : b ≤ 1)
    (h : θ + arctan (profile P θ) + arcsin (b*sin θ) = π/2) :
    π/16 ≤ θ := by
  by_contra! hsmall
  have ha : 6*θ < π/2 := by linarith [pi_pos]
  have hm := arctan_le_arctan (profile_le ht ha hz)
  rw [arctan_tan (by linarith [pi_pos]) ha] at hm
  have hs : b*sin θ ≤ sin θ :=
    mul_le_of_le_one_left (sin_nonneg_of_nonneg_of_le_pi ht (by linarith)) hb
  have hg := arcsin_le_arcsin hs
  rw [arcsin_sin (by linarith [pi_pos]) hlt.le] at hg
  linarith

theorem response_le {d : ι} (h : Inputs P D θ d)
    (ht : π/16 ≤ θ) (hlt : θ < π/2) : profile P θ ≤ response P D θ d := by
  have hp : 0 ≤ θ := by linarith [pi_pos]
  have hq : 157/800 ≤ tan θ := by linarith only [pi_gt_d2,ht,le_tan hp hlt]
  exact (h.six hp hlt).compare P.hp P.hq P.hr hp hlt hq

def restore (b m : ℝ) := m + b*√(1+m^2)

theorem restore_mono {u v : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ v) :
    restore b u ≤ restore b v := by
  have hs := pow_le_pow_left₀ hu h 2
  exact add_le_add h (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hb)

def average (P : Parameters) (D : Wiring ι) (θ : ℝ) :=
  (∑ d, response P D θ d) / (Fintype.card ι : ℝ)

theorem profile_le_average [Nonempty ι] (h : ∀ d, Inputs P D θ d)
    (ht : π/16 ≤ θ) (hlt : θ < π/2) : profile P θ ≤ average P D θ := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [average, le_div_iff₀ hn,mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun d _ => response_le (h d) ht hlt)

end K34
end
end StarCover
