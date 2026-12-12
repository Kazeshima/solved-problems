import WernerHolevo.Assemble
import WernerHolevo.Waves

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

variable {r : ℕ} {x : ℕ → ℝ}

theorem Root.inner (h : Root r x) (hr : 0 < r)
    (i : Half r) (a b c d : D r) :
    (∑ j, family x (i,j) a b * conj (family x (i,j) c d)) =
      (warped x i (radius (a-b)) * conj (warped x i (radius (c-d)))) *
        (n r * pick (a+b=c+d)) := by
  let l := warped x i (radius (a-b)) * chirp x i ((a+b)^2)
  let k := warped x i (radius (c-d)) * chirp x i ((c+d)^2)
  have he (j) :
      family x (i,j) a b * conj (family x (i,j) c d) =
      (l * conj k) * (wave j (a+b) * conj (wave j (c+d))) := by
    rw [h.folded hr, h.folded hr, map_mul, mul_mul_mul_comm]
  simp_rw [he]
  rw [← mul_sum,show (∑ j, wave j (a+b) * conj (wave j (c+d))) = _ from
    harmonic (ZMod.val_lt (a+b)) (ZMod.val_lt (c+d)),(ZMod.val_injective _).eq_iff]
  by_cases hs : a+b=c+d
  · have hs' : l * conj k =
        warped x i (radius (a-b)) * conj (warped x i (radius (c-d))) := by
      unfold l k
      rw [hs,(h.chirp_unit hr _ _).scale]
    rw [hs']
  simp [hs]

def Root.package (h : Root r x) (hr : 0 < r) : Table (D r) (Half r × Fin (n r)) where
  entry := family x
  covers _ _ := True
  good ij := (h.circulant hr ij.1).gauge (vertex x ij.1 ij.2)
    (fun a => (wave_unit _ _).mul (h.chirp_unit hr _ _))
  coeff a b c d := by
    rw [Fintype.sum_prod_type,pick_yes trivial,mul_one,order]
    simp_rw [h.inner hr]
    rw [← sum_mul]
    by_cases hs : a+b=c+d
    · rw [pick_yes hs,mul_one,← mul_assoc,h.basis _ _ _ _ hs,mul_comm]
    have hn : ¬ Same a b c d := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hs rfl
      exact hs (add_comm _ _)
    rw [pick_no hs,pair_zero hn]
    ring

theorem construct (hr : 0 < r) (h : Solved r) : Optimal (Fin (n r)) := by
  obtain ⟨x,hx⟩ := root_of_solved h
  have g : Optimal (D r) := by
    apply Table.single (hx.package hr) (fun _ _ => trivial)
    simp [order,Half,m,n]
    ring
  exact g.congr (cast _)

end Small

end WernerHolevo
