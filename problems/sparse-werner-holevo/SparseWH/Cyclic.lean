import SparseWH.Restore

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

open WernerHolevo.Matching

variable {m : ℕ} {J : Type} [Fintype J] (f : J ↪ Fin m × Bool)

def turn : Site (Color m) J → Site (Color m) J → Site (Color m) J
  | .inl (i,s,t) => regular f i s t
  | .inr (j,z) => restore f j z

theorem turn_inv (q) : Function.Involutive (turn f q) := by
  rcases q with ⟨i,s,t⟩|⟨j,z⟩
  · exact regular_inv f _ _ _
  exact restore_inv f _ _

theorem reverse {x y} (h : ∃ q, turn f q x=y) : ∃ q, turn f q y=x := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q,turn_inv f q _⟩

theorem always (i s t k) : ∃ q, turn f q (left i s k) = right i t k := by
  by_cases h : ∃ j, chosen f j=k
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨z,hz⟩ := restored f i s t j
    exact ⟨.inr (j,z),hz⟩
  exact ⟨.inl (i,s,t),regular_retain f i s t k h⟩

theorem linked (i : Color m) (e : Fin m) (a b x y : Bool) :
    ∃ q, turn f q (.inl (lo i e,a,x)) = .inl (hi i e,b,y) := by
  simpa [left,right] using always f i (b ^^ x) (a ^^ y) (e,a,b)

def cyclic : Frame (group (I := Color m) (J := J)) where
  mate := turn f
  inv := turn_inv f
  fixed := by
    rintro (⟨i,s,t⟩|⟨j,z⟩) x
    · exact regular_eq f _ _ _ _
    exact restore_eq f _ _ _
  meet := by
    rintro (⟨u,a,x⟩|⟨j,z⟩) (⟨v,b,y⟩|⟨k,w⟩) h
    · rcases edge u v (fun e => h (congrArg some e)) with ⟨i,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact linked f i e a b x y
      exact reverse f (linked f i e b a y x)
    · obtain ⟨i,s,t,h⟩ := extra_meet f u a x k w
      exact ⟨.inl (i,s,t),h⟩
    · obtain ⟨i,s,t,h⟩ := extra_meet f v b y j z
      exact reverse f ⟨.inl (i,s,t),h⟩
    exact (h rfl).elim

theorem family {d : ℕ} (h : d ≤ 2*m) (hs : Kit 4) (he : Kit (2*d)) :
    Kit (4*(2*m+1) + 2*d) := by
  let f : Fin d ↪ Fin m × Bool := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simp; omega))
  simpa [Color,ZMod.card] using assemble (cyclic f) hs (by simpa using he)

end Houses

end SparseWH
