import SparseWH.Insert

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Insert

open Ports

variable {k : ℕ}

theorem grow_alloc {C : Type} {L : C → Tag} {d : ℕ} (hk : 3 ≤ k) (p q : Fin k → Mark)
    (h : ∀ i : Fin k, i.val = 0 → q i = plain)
    (hL : Assigned (Sum.elim L (Field.tag (net hk p q))) d) :
    Assigned (Sum.elim L (Field.tag (grow hk p q d))) (d+4) := by
  let f : (C ⊕ Key k) ⊕ (Bool × Bool × Bool) → C ⊕ Key (k+2)
    | .inl (.inl a) => .inl a
    | .inl (.inr (i,x,y)) => .inr (Fin.castAdd 2 i,x,y)
    | .inr (b,x,y) => .inr (atEnd k b,x,y)
  apply (hL.stack small_assigned).transport f
  · rintro (a|⟨i,x,y⟩)
    · exact ⟨.inl (.inl a),rfl⟩
    by_cases hi : i.val < k
    · exact ⟨.inl (.inr (⟨i.val,hi⟩,x,y)),rfl⟩
    by_cases hi' : i.val = k
    · exact ⟨.inr (false,x,y), by simp [f,atEnd,Fin.ext_iff,hi']⟩
    have hu : i.val = k+1 := by omega
    exact ⟨.inr (true,x,y),by simp [f,atEnd,Fin.ext_iff,hu]⟩
  rintro ((a|⟨i,x,y⟩)|⟨b,x,y⟩)
  · rfl
  · exact grow_old _ _ _ _ h _ _ _
  exact grow_new _ _ _ _ h _ _ _


theorem grow_sep (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = plain)
    (hs : Field.separated (net hk p q)) :
    Field.separated (grow hk p q d) := by
  intro j
  rcases alternatives j with ⟨i,rfl⟩|⟨b,rfl⟩
  · simp only [Field.dense,grow,net,extend_old,extend_next q h]
    exact hs i
  simp only [Field.dense,grow,net,extend_end,extend_after q hk h]
  cases b <;> decide

theorem grow_spaced (hk : 3 ≤ k) (p q : Fin k → Mark) (d : ℕ)
    (h : ∀ i : Fin k, i.val = 0 → q i = plain)
    (hs : Field.spaced (net hk p q)) :
    Field.spaced (grow hk p q d) := by
  intro j
  rcases alternatives j with ⟨i,rfl⟩|⟨b,rfl⟩
  · by_cases hi : i.val+1 < k
    · have he : finRotate (k+2) (Fin.castAdd 2 i) = Fin.castAdd 2 (finRotate k i) := by
        apply Fin.ext
        simp only [turn_val,Fin.coe_castAdd]
        split_ifs <;> omega
      simp only [Field.dense,grow,net,he,extend_old,extend_next q h]
      exact hs i
    have he : (finRotate k i).val = 0 := by rw [turn_val,if_neg hi]
    simp only [Field.dense,grow,net,extend_old,extend_next q h,h _ he]
    simp [plain]
  simp only [Field.dense,grow,net,extend_end,extend_after q hk h]
  cases b <;> simp [plain]

end Insert

end SparseWH
