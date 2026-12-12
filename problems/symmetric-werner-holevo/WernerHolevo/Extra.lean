import WernerHolevo.Square

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Loops.Square

def num (a : X) := 2*a.1.toNat + a.2.toNat
def shift (a : X) := if a.1 then a.2.toNat else 2*a.2.toNat
def index (a b : X) := if a = b then num a else shift a + shift b

def diag (a b : X) (z : ℂ) : ℂ := if a=b then z ^ num a else 0
def N (a b : X) : ℂ := if a.1=b.1 then 0 else if a.2 ∧ b.2 then -d else d

def slots : Chart X :=
  fun a b => ⟨index a b,fun t => if t then N a b else if a=b then 1 else 0⟩

set_option maxHeartbeats 600000 in
theorem hGood : Good N := by
  constructor
  · intro a b
    simp only [N,eq_comm,and_comm]
  rintro ⟨x,i⟩ ⟨y,j⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp +decide only [N,pick,↓reduceIte] <;> norm_num [abs_d]

theorem off (a b : X) (z : ℂ) :
    (slots a b).atPhase true z = N a b * z^shift a * z^shift b := by
  by_cases h : a=b
  · subst b
    simp [Slot.atPhase,slots,N]
  simp [Slot.atPhase,slots,index,h,pow_add,mul_assoc]

theorem on (a b : X) (z : ℂ) : (slots a b).atPhase false z = diag a b z := by
  by_cases h : a=b <;> simp [Slot.atPhase,slots,index,diag,h]

theorem lives (a b : X) : (slots a b).live ↔ Adj a b := by
  rw [Slot.live]
  by_cases h : a=b
  · exact iff_of_true ⟨false, by simp [slots,h]⟩ (Or.inl h)
  by_cases k : a.1=b.1
  · simp [Adj,h,k,slots,N]
  exact iff_of_true ⟨true,by simp [slots,N,k]; split <;> simp [d_ne]⟩ (Or.inr k)

theorem index_bound :
    ∀ a b : X, (a=b ∨ a.1≠b.1) → index a b < 4 := by decide +kernel

set_option synthInstance.maxSize 4096 in
theorem unique :
    ∀ a b c e : X, (a=b ∨ a.1≠b.1) → (c=e ∨ c.1≠e.1) → index a b = index c e →
      ((a=b ↔ c=e) → ((a=c ∧ b=e) ∨ (a=e ∧ b=c))) := by decide +kernel

theorem single : Feasible Adj := by
  have hv : Valid slots (Fintype.card X) := {
    symm := by
      intro a b
      by_cases h : a = b
      · subst b; rfl
      simp only [slots,N,index,and_comm,eq_comm,Nat.add_comm,h,Ne.symm h,↓reduceIte]
    gram := by
      rintro (_|_) z hz a c
      · simp_rw [on]
        rw [sum_eq_single a]
        · by_cases h : a=c
          · subst c
            simp only [diag, ↓reduceIte,pick_yes]
            exact hz.pow _
          simp [diag,h,Ne.symm h]
        · intro b _ h
          simp [diag,Ne.symm h]
        simp
      simp_rw [off]
      exact (hGood.gauge (fun x => z^shift x) (fun _ => hz.pow _)).gram _ _
    bound := fun a b h => index_bound _ _ ((lives _ _).mp h)
    weight := by
      intro a b hab
      rw [Slot.inner,Fintype.sum_bool]
      rcases (lives _ _).mp hab with h|k
      · subst b
        norm_num [slots,N]
      have h : a ≠ b := fun he => k (congrArg Prod.fst he)
      simp [slots,N,h,k]
      split <;> norm_num [abs_d]
    orth := by
      intro a b c e h g hidx hne
      have hh := unique a b c e ((lives _ _).mp h) ((lives _ _).mp g) hidx
      have ht : ¬ (a=b ↔ c=e) := mt hh hne
      by_cases h₁ : a=b <;> by_cases h₂ : c=e
      · exact (ht (iff_of_true h₁ h₂)).elim
      · subst b
        simp [Slot.inner,Fintype.sum_bool,slots,N,h₂]
      · subst e
        simp [Slot.inner,Fintype.sum_bool,slots,N,h₁]
      exact (ht (iff_of_false h₁ h₂)).elim
  }
  exact ⟨⟨slots,hv⟩,fun a b => (lives a b).mpr⟩

end Loops.Square

end WernerHolevo
