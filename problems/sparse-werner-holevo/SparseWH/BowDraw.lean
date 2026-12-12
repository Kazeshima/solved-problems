import SparseWH.BowTag

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Bow

def drawing (f : ℕ) : Drawing (labels f) edge where
  chart := chart f
  symm := symmetric f
  gram := gauge f
  source := by
    rintro (_|⟨b,x⟩) (_|⟨c,y⟩) h
    · simp [Slot.live,chart,core] at h
    · obtain ⟨hl,hw⟩ := spoke f c y
      refine ⟨(c,if y then 4 else 3),?_,hl,?_⟩
      · cases y <;> exact Or.inl ⟨rfl,rfl⟩
      simpa using hw
    · obtain ⟨hl,hw⟩ := spoke f b x
      rw [symmetric]
      refine ⟨(b,if x then 4 else 3),?_,hl,?_⟩
      · cases x <;> exact Or.inr ⟨rfl,rfl⟩
      simpa using hw
    by_cases hbc : b=c
    · subst c
      obtain ⟨k,he,hl,hw⟩ := wing f b x y
      exact ⟨k,he,hl,by simpa [endpoint] using hw⟩
    simp [Slot.live,chart,core,hbc] at h

theorem live (f a b) (h : E a b) : ((drawing f).chart a b).live := by
  rcases a with _|⟨u,x⟩ <;> rcases b with _|⟨v,y⟩
  · exact h.elim
  · exact ⟨v,by simpa [drawing,chart,core] using halfRoot_ne⟩
  · exact ⟨u,by simpa [drawing,chart,core] using halfRoot_ne⟩
  change u=v at h
  subst v
  refine ⟨u,?_⟩
  cases x <;> cases y <;> norm_num [drawing,chart,core,pairAmp]

theorem slim : Slim 3 E := by
  apply (drawing 0).slim _ (thin 0) (live 0)
  rw [show Fintype.card X=5 by simp [X,Route.Core,Sites]]
  apply Assigned.of_check
  unfold Assigned.check
  decide +kernel

end Bow

end SparseWH
