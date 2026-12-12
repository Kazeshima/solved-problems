import SparseWH.Ink

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! The three transport arguments of WernerHolevo.Allocate use only the
    frequency projection, so they apply unchanged to the extended labels. -/
def Tag.plus (f : ℕ) (u : Tag) : Tag := ⟨f+u.freq,u.ink⟩

namespace Assigned

variable {A B : Type} {L : A → Tag} {R : B → Tag} {n m : ℕ}

theorem stack (h : Assigned L n) (k : Assigned R m) :
    Assigned (Sum.elim L (fun i => (R i).plus n)) (n+m) where
  bound := by
    rintro (a|b)
    · exact lt_of_lt_of_le (h.bound a) (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (k.bound b) n
  apart := by
    rintro (a|a) (b|b) hab he
    · exact h.apart _ _ (fun e => hab (congrArg Sum.inl e)) he
    · have h' := h.bound a
      change (L a).freq = n + (R b).freq at he
      omega
    · have h' := h.bound b
      change n + (R a).freq = (L b).freq at he
      omega
    exact k.apart _ _ (fun e => hab (congrArg Sum.inr e)) (Nat.add_left_cancel he)

theorem transport (h : Assigned L n) (f : A → B) (hf : Function.Surjective f)
    (he : ∀ i, R (f i) = L i) : Assigned R n where
  bound := by
    intro b
    obtain ⟨a,rfl⟩ := hf b
    rw [he]
    exact h.bound _
  apart := by
    intro i j
    obtain ⟨a,rfl⟩ := hf i
    obtain ⟨b,rfl⟩ := hf j
    rw [he,he]
    exact fun hab => h.apart _ _ fun e => hab (congrArg f e)

theorem embed (h : Assigned R n) (f : A → B) (hf : Function.Injective f)
    (he : ∀ i, L i = R (f i)) : Assigned L n where
  bound a := by rw [he]; exact h.bound _
  apart a b hab := by rw [he,he]; exact h.apart _ _ (mt (@hf a b) hab)

end Assigned

end SparseWH
