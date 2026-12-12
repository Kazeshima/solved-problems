import MirrorSchur.Segments

/-! Real positive definite triples attain all intermediate ratios. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
def realValues (n k : ℕ) : Set ℝ :=
  {x | ∃ A B D : Mat (Fin n), A.PosDef ∧ B.PosDef ∧ D.PosDef ∧
    isReal A ∧ isReal B ∧ isReal D ∧ 0 < e (L A B D) k ∧
    x = e (R A B D) k / e (L A B D) k}

theorem between {a b : ℝ} (ha : a ∈ values n m) (hb : b ∈ values n m) (hm : m ≤ n) :
    Set.Icc a b ⊆ realValues n m := by
  obtain ⟨A,B,D,a₁,b₁,d₁,i₁,j₁,k₁,_,rfl⟩ := ha
  obtain ⟨P,Q,H,a₂,b₂,d₂,i₂,j₂,k₂,_,rfl⟩ := hb
  let l := fun t => e (L (segment A P t) (segment B Q t) (segment D H t)) m
  let r := fun t => e (R (segment A P t) (segment B Q t) (segment D H t)) m
  have hc := segment_cont A P
  have hd := segment_cont B Q
  have he := segment_cont D H
  have hs := (hc.add hd).add he
  have ht := ((hc.pow 2).add (hd.pow 2)).add (he.pow 2)
  have hu := ((hc.pow 3).add (hd.pow 3)).add (he.pow 3)
  have cl : Continuous l := (e_continuous m).comp
    (continuous_const.smul ((hs.pow 3).add (continuous_const.smul hu)))
  have cr : Continuous r := (e_continuous m).comp
    (continuous_const.smul ((hs.mul ht).add (ht.mul hs)))
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < l t :=
    e_pos (l_pos (segment_pd a₁ a₂ ht) (segment_pd b₁ b₂ ht) (segment_pd d₁ d₂ ht)) hm
  have cf : ContinuousOn (fun t => r t / l t) (Set.Icc (0:ℝ) 1) :=
    cr.continuousOn.div cl.continuousOn (fun t h => (pos t h).ne')
  intro x hx
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one cf
    (show x ∈ Set.Icc (r 0 / l 0) (r 1 / l 1) by simpa [r,l,segment] using hx)
  exact ⟨_,_,_,segment_pd a₁ a₂ ht, segment_pd b₁ b₂ ht, segment_pd d₁ d₂ ht,
    segment_real i₁ i₂ _, segment_real j₁ j₂ _, segment_real k₁ k₂ _, pos t ht,eq.symm⟩

end
end MirrorSchur
