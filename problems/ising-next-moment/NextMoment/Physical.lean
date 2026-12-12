import NextMoment.SpinSum

/-! The normalized expansion of the physical signed spin sum has precisely the moments q. -/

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

variable (G : Cover V E I) (A : Finset E) (sites : Finset (V × I))

theorem pinned_identity (M : Gas (V × I)) (a : V) (x : I) (b : V → ℝ) :
    M.Z (b ∘ Prod.fst) =
      M.part (b ∘ Prod.fst) Prod.fst (univ.erase (a,x)) +
        MvPolynomial.X a * M.N (b ∘ Prod.fst) a x := by
  let p := (a,x)
  let c := b ∘ (Prod.fst : V × I → V)
  have he := M.part_insert c Prod.fst (not_mem_erase p univ)
  have hf := M.part_pin_insert c Prod.fst (not_mem_erase p univ)
  rw [insert_erase (mem_univ p)] at he hf
  unfold Gas.N Gas.Z
  rw [he,← hf]
  have hh : p.1 = a := rfl
  rw [hh,mul_comm (MvPolynomial.C (c p)),mul_assoc]

theorem downSum_pinned :
    G.downSum P A = X * pinned (G.gas A P.tau) G.a G.x (G.vertex P A) := by
  rw [downSum_eq,← partition_eq,partition,pinned_identity, map_add,sumOn_eq,
    add_sub_cancel_left,map_mul]
  simp [pinned,uniform]

def signedSum :=
  ∑ S ∈ (univ : Finset (V × I)).powerset,
    if (G.a,G.x) ∈ S then -(G.term P A S) else G.term P A S

theorem signed_eq : G.signedSum P A = G.sumOn P A univ - C ℝ 2 * G.downSum P A := by
  unfold signedSum sumOn downSum
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  rw [show (C ℝ 2 : Series) = 2 by rw [map_ofNat]]
  split <;> ring

theorem physical_mag :
    G.mag P A * G.sumOn P A univ = G.signedSum P A := by
  rw [signed_eq,← partition_eq,downSum_pinned,mag,magnetization,sub_mul,one_mul,
    mul_assoc,mul_assoc,down_mul]

theorem sum_unit : constantCoeff ℝ (G.sumOn P A univ) = 1 := by
  rw [← partition_eq,partition_unit]

theorem physical_q (f : ℕ → ℝ) :
    (∀ d, X^(d+1) ∣ G.signedSum P A - HighField.expansion f d * G.sumOn P A univ) ↔
      f = G.q P A := by
  constructor
  · intro h
    apply HighField.Represents.unique
    intro d
    have hh := h d
    rw [← physical_mag,← sub_mul] at hh
    have e := dvd_mul_of_dvd_left hh (G.sumOn P A univ)⁻¹
    rwa [mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [sum_unit]; norm_num),mul_one] at e
  · rintro rfl d
    rw [← physical_mag,← sub_mul]
    exact dvd_mul_of_dvd_left (G.q_spec P A d) _

end Cover
end
end NextMoment
