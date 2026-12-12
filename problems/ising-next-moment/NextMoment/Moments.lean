import NextMoment.Readout

/-! Rooted high-field moments of a finite permutation cover, with the original sheet fixed. -/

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

def mag (G : Cover V E I) (P : Parameters E) (A : Finset E) :=
  magnetization (G.gas A P.tau) G.a G.x (G.vertex P A)

def q (G : Cover V E I) (P : Parameters E) (A : Finset E) := HighField.moment (G.mag P A)

theorem q_spec (G : Cover V E I) (P : Parameters E) (A : Finset E) :
    HighField.Represents (G.mag P A) (G.q P A) := HighField.represents _

@[simp] theorem q_zero (G : Cover V E I) (P : Parameters E) (A : Finset E) :
    G.q P A 0 = 1 := by
  simp [q,HighField.moment,linear_zero,mag,magnetization]

theorem q_scaled (G : Cover V E I) (P : Parameters E) (A : Finset E)
    {n d : ℕ} (h : n ≤ d) :
    4^(n+1) * (G.q P A (n+1) - G.base.q P A (n+1)) = 2 * readout n (G.diagonal P A d) :=
  change_variable (G.gas A P.tau) (G.base.gas A P.tau) G.a G.x (G.vertex P A) h

theorem First.dvd (h : G.First A d) : X^(d-1) ∣ G.diagonal P A d := by
  rw [X_pow_dvd_iff]
  exact fun n hn => h.vanish P (by omega)

theorem First.equal (h : G.First A d) (k : ℕ) (hk : k < d) :
    G.q P A k = G.base.q P A k := by
  cases k with
  | zero => simp
  | succ k =>
    have hv : X^(k+1) ∣ G.diagonal P A d := (pow_dvd_pow _ (by omega)).trans (h.dvd P)
    have he := G.q_scaled P A (by omega : k ≤ d)
    rw [readout_zero hv,mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem First.leading_exact (h : G.First A d) :
    4^d * (G.q P A d - G.base.q P A d) = 2 * G.totalMass P A d := by
  have hh := h.two
  have he := G.q_scaled P A (Nat.sub_le d 1)
  rw [Nat.sub_add_cancel (by omega),readout_first (h.dvd P),h.leading P] at he
  exact he

theorem First.next_exact (h : G.First A d) :
    4^(d+1) * (G.q P A (d+1) - G.base.q P A (d+1)) =
      2 * G.totalMass P A (d+1) + G.totalNext P A d := by
  have hh := h.two
  rw [G.q_scaled P A (le_refl d),readout_next (by omega) (h.dvd P),h.leading P]
  linarith only [h.second P]

end Cover
end
end NextMoment
