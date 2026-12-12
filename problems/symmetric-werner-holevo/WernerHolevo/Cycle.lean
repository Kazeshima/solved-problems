import WernerHolevo.Seed

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Ports

variable {C : Type} {L : C → Mark} {m k : ℕ}

def Cert (L : C → Mark) (m k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k) (p q : Fin k → Mark),
    (∀ i : Fin k, i.val = 0 → q i = A) ∧
    Allocation (Sum.elim L (net hk p q).label) (m+2*k)

theorem Cert.step (h : Cert L m k) : Cert L m (k+2) := by
  obtain ⟨hk,p,q,hq,hL⟩ := h
  refine ⟨by omega, extend p ⟨m+2*k,0⟩ ⟨m+2*k+2,0⟩,extend q A B,?_,?_⟩
  · intro i hi
    rw [extend,dif_pos (show i.val < k by omega)]
    exact hq _ hi
  rw [show m + 2*(k+2) = m+2*k+4 by omega]
  exact grow_alloc hk p q hq hL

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

theorem startO : Cert short 5 3 := by
  refine ⟨by decide,L₃,R₃,?_,odd_start⟩
  decide +kernel

theorem startE : Cert long 5 4 := by
  refine ⟨by decide,L₄,R₄,?_,even_start⟩
  decide +kernel

theorem startB : Cert (Empty.elim : Empty → Mark) 0 4 := by
  refine ⟨by decide,L₀,R₀,?_,blank_start⟩
  decide +kernel

/-- An isolated doubled even cycle needs no additional vertices. -/
theorem even_cycle (hk : 4 ≤ k) (he : k%2=0) : Feasible (cyclic k) := by
  obtain ⟨hk,p,q,_,h⟩ := startB.expand hk he
  let P := net hk p q
  apply P.drawing.feasible
  · rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_bool,Nat.mul_comm k]
    rw [zero_add] at h
    exact h.embed Sum.inr Sum.inr_injective (fun _ => rfl)
  exact fun a b ha => P.present a b ha

def K5 (a b : Five.X) : Prop := a ≠ b

/-- A single K5 resolves the parity defect of a cycle of either parity. -/
theorem main_cycle (hk : 3 ≤ k) : Feasible (disjoint K5 (cyclic k)) := by
  have aux (m : Five.X → Mark) (bias : ℕ)
      (hm : ∀ a b, a ≠ b → bias ≤ (m a).freq + (m b).freq)
      (h : Cert (paintEdge m bias (Subtype.val : Five.Edge → _)) 5 k) :
      Feasible (disjoint K5 (cyclic k)) := by
    obtain ⟨hk,p,q,_,hL⟩ := h
    let P := net hk p q
    let F := Five.gauge m bias hm
    apply (F.paint.join P.drawing).feasible
    · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,Fintype.card_bool,Nat.mul_comm k]
      exact hL
    rintro (a|a) (b|b) hab
    · exact F.live ((Five.active _ _).mpr hab)
    · exact False.elim hab
    · exact False.elim hab
    exact P.present a b hab
  by_cases he : k%2=0
  · exact aux seedE 2 (by decide +kernel) (startE.expand (by omega) he)
  exact aux seedO 1 (by decide +kernel) (startO.expand hk (by omega))

end Ports

end WernerHolevo
