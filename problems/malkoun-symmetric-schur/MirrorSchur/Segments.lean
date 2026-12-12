import MirrorSchur.Strict
import MirrorSchur.Sharp

/-! Positive denominators and the open segment between two witnesses. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

open Filter Topology
variable {n k : ℕ} {A B D : Mat (Fin n)}

theorem pos_scale (a : A.PosDef) {t : ℝ} (ht : 0 < t) : ((t:ℂ) • A).PosDef := by
  refine ⟨(scale_psd a.posSemidef ht.le).1,?_⟩
  intro v hv
  rw [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by simpa [Complex.pos_iff] using ht) (a.2 v hv)

theorem l_pos (a : A.PosDef) (b : B.PosDef) (d : D.PosDef) : (L A B D).PosDef := by
  have p : (S A B D).PosDef := (a.add b).add d
  have p3 : (S A B D ^ 3).PosDef := by
    have r := p.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit p.isUnit)
    rwa [p.1.eq, ← sq, ← pow_succ] at r
  have q : (U A B D).PosSemidef :=
    ((a.posSemidef.pow 3).add (b.posSemidef.pow 3)).add (d.posSemidef.pow 3)
  simpa only [L, Complex.ofReal_ofNat] using pos_scale
    (p3.add_posSemidef (scale_psd q (c := 6) (by norm_num))) (t := 2) (by norm_num)

theorem e_pos (a : A.PosDef) (h : k ≤ n) : 0 < e A k := by
  rw [spectrum a.1, esymm]
  apply sum_pos (fun s _ => prod_pos (fun i _ => a.eigenvalues_pos i))
  obtain ⟨s,hs,hh⟩ := le_card_iff_exists_subset_card.mp
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨s, mem_powersetCard.mpr ⟨hs,hh⟩⟩

def segment (A B : Mat (Fin n)) (t : ℝ) :=
  (((1-t:ℝ):ℂ) • A) + ((t:ℂ) • B)

theorem segment_cont (A B : Mat (Fin n)) : Continuous (segment A B) := by
  unfold segment
  fun_prop

theorem segment_pd (a : A.PosDef) (b : B.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (segment A B t).PosDef := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    simpa [segment]
  exact (pos_scale b h).posSemidef_add (scale_psd a.posSemidef (sub_nonneg.mpr ht.2))

theorem segment_real (a : integral A) (b : integral B) (t : ℝ) :
    isReal (segment A B t) := by
  intro i j
  obtain ⟨u,hu⟩ := a i j
  obtain ⟨v,hv⟩ := b i j
  simp [segment, hu, hv, Complex.mul_im]

end
end MirrorSchur
