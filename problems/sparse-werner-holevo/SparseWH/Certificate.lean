import SparseWH.Grow
import SparseWH.FieldThin

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Cycle

open Ports Insert

variable {C : Type} {L : C → Tag} {m k : ℕ}

def Cert (L : C → Tag) (m k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k) (p q : Fin k → Mark),
    (∀ i : Fin k, i.val = 0 → q i = plain) ∧
    Field.separated (net hk p q) ∧ Field.spaced (net hk p q) ∧
    Assigned (Sum.elim L (Field.tag (net hk p q))) (m+2*k)

theorem Cert.step (h : Cert L m k) : Cert L m (k+2) := by
  obtain ⟨hk,p,q,hq,hs,ht,hL⟩ := h
  refine ⟨by omega, extend p ⟨m+2*k,0⟩ ⟨m+2*k+2,0⟩,extend q plain unit,
    ?_,grow_sep hk p q _ hq hs,grow_spaced hk p q _ hq ht,?_⟩
  · intro i hi
    rw [extend,dif_pos (show i.val < k by omega)]
    exact hq _ hi
  rw [show m + 2*(k+2) = m+2*k+4 by omega]
  exact Insert.grow_alloc hk p q hq hL

theorem Cert.expand (h : Cert L m k) {j : ℕ} (hj : k ≤ j) (he : j%2=k%2) :
    Cert L m j := by
  suffices hh : ∀ n : ℕ, Cert L m (k + n*2) from by
    convert hh ((j-k)/2) using 1
    omega
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.step

def four_p : Fin 4 → Mark := ![⟨0,0⟩,⟨2,0⟩,⟨4,0⟩,⟨6,0⟩]
def four_q : Fin 4 → Mark := ![plain,unit,plain,unit]

theorem start_empty : Cert (Empty.elim : Empty → Tag) 0 4 := by
  refine ⟨by decide,four_p,four_q,?_,?_,?_,Assigned.of_check ?_⟩
  · decide +kernel
  · unfold Field.separated
    decide +kernel
  · unfold Field.spaced
    decide +kernel
  unfold Assigned.check
  decide +kernel

theorem even (hk : 4 ≤ k) (he : k%2=0) : Slim 3 (cyclic k) := by
  obtain ⟨hk,p,q,_,hs,ht,h⟩ := start_empty.expand hk he
  let P := net hk p q
  apply (Field.drawing P hs).slim
  · rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_bool,Nat.mul_comm k]
    rw [zero_add] at h
    exact h.embed Sum.inr Sum.inr_injective (fun _ => rfl)
  · exact Field.thin P ht
  exact fun a b ha => Field.present P hs a b ha

theorem Cert.slim {V : Type} [Fintype V] {edge : C → V × V} {E : V → V → Prop}
    (h : Cert L (Fintype.card V) k) (D : Drawing L edge)
    (ht : Thin 3 D.chart) (hD : ∀ a b, E a b → (D.chart a b).live) :
    Slim 3 (disjoint E (cyclic k)) := by
  obtain ⟨hk,p,q,_,hs,hu,h⟩ := h
  let P := net hk p q
  apply (D.join (Field.drawing P hs)).slim
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm k]
    exact h
  · exact Drawing.thin_join ht (Field.thin P hu)
  rintro (a|a) (b|b) hab
  · exact hD a b hab
  · exact False.elim hab
  · exact False.elim hab
  exact Field.present P hs a b hab

end Cycle

end SparseWH
