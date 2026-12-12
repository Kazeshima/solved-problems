import Ising.Ratio

/-!
Switching the names of the two sheets preserves the partition function
and the agreement at a site. Every signing also has the deck involution.
-/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} (G : Data V A) (χ : V → Bool)

def swap (χ : V → Bool) : Pairing V ≃ Pairing V where
  toFun ρ p := ρ (p.1, if χ p.1 then !p.2 else p.2)
  invFun ρ p := ρ (p.1, if χ p.1 then !p.2 else p.2)
  left_inv ρ := by funext p; rcases p with ⟨x,i⟩; cases h : χ x <;> simp [h]
  right_inv ρ := by funext p; rcases p with ⟨x,i⟩; cases h : χ x <;> simp [h]

def switches (t u : A → Bool) (F : Finset A) : Prop :=
  ∀ a ∈ F, t a = xor (u a) (xor (χ (G.left a)) (χ (G.right a)))

def Balanced (t : A → Bool) (F : Finset A) : Prop :=
  ∃ χ : V → Bool, G.switches χ t (fun _ => false) F

theorem swap_bond {t u : A → Bool} {F : Finset A} (h : G.switches χ t u F)
    {a : A} (ha : a ∈ F) (ρ : Pairing V) : G.bond t a (swap χ ρ) = G.bond u a ρ := by
  simp only [bond,edge,lift,swap,Equiv.coe_fn_mk,h a ha]
  cases χ (G.left a) <;> cases χ (G.right a) <;> cases u a <;> simp [mul_comm]

def pin (x : V) : Func V := fun ρ => agr (ρ (x,true)) (ρ (x,false))

theorem swap_pin (x : V) (ρ : Pairing V) : pin x (swap χ ρ) = pin x ρ := by
  simp only [pin,swap,Equiv.coe_fn_mk]
  cases χ x
  · rfl
  · change agr (ρ (x,false)) (ρ (x,true)) = _
    cases ρ (x,true) <;> cases ρ (x,false) <;> rfl

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem swap_weight {t u : A → Bool} {F : Finset A} (h : G.switches χ t u F)
    (ρ : Pairing V) : (G.lift t).weight (both F) (swap χ ρ) = (G.lift u).weight (both F) ρ := by
  rw [lift_weight,lift_weight,prod_apply,prod_apply]
  congr 1
  · simp only [fieldFactor,Fintype.prod_prod_type,Fintype.prod_bool,swap,Equiv.coe_fn_mk]
    refine prod_congr rfl fun v _ => ?_
    cases χ v <;> simp [mul_comm]
  exact prod_congr rfl fun a ha => G.swap_bond χ h ha ρ

theorem balanced_Z {t : A → Bool} {F : Finset A} (h : G.Balanced t F) :
    (G.lift t).Z (both F) = G.Z F ^ 2 := by
  obtain ⟨χ,hχ⟩ := h
  rw [← G.trivial_Z]
  symm
  exact Fintype.sum_equiv (swap χ) _ _ fun ρ => (G.swap_weight χ hχ ρ).symm

theorem deck (t : A → Bool) (F : Finset A) (x : V) :
    (G.lift t).M (both F) (x,true) = (G.lift t).M (both F) (x,false) := by
  have hh : G.switches (fun _ => true) t t F := by simp [switches]
  refine Fintype.sum_equiv (swap (fun _ => true)) _ _ fun ρ => ?_
  rw [G.swap_weight _ hh]
  rfl

theorem avg_pin (t : A → Bool) (F : Finset A) (x : V) (i : Bool) :
    (G.lift t).avg (both F) (pin x) = (G.lift t).M (both F) (x,i) := by
  have hh : ∀ i, (G.lift t).M (both F) (x,i) = (G.lift t).M (both F) (x,true) := by
    rintro (_|_)
    · exact (G.deck t F x).symm
    · rfl
  apply mul_left_cancel₀ two_ne
  rw [hh i,two_mul,two_mul]
  conv => rhs; arg 2; rw [G.deck t F x]
  simp only [avg,M,← sum_add_distrib,← mul_add,pin,agr_add]

theorem trivial_M (F : Finset A) (x : V) :
    (G.lift (fun _ => false)).M (both F) (x,true) = G.Z F * G.M F x := by
  rw [mul_comm]
  symm
  rw [M,Z, Finset.sum_mul_sum, ← Fintype.sum_prod_type
    (fun p : Spin V × Spin V => G.weight F p.1 * sign (p.1 x) * G.weight F p.2)]
  refine Fintype.sum_equiv join _ _ fun p => ?_
  rw [G.trivial_weight F p.1 p.2]
  change _ = _ * sign (p.1 x)
  ring

theorem balanced_M {t : A → Bool} {F : Finset A} (h : G.Balanced t F) (x : V) (i : Bool) :
    (G.lift t).M (both F) (x,i) = G.Z F * G.M F x := by
  obtain ⟨χ,hχ⟩ := h
  rw [← G.trivial_M,← G.avg_pin,← G.avg_pin]
  symm
  refine Fintype.sum_equiv (swap χ) _ _ fun ρ => ?_
  rw [G.swap_weight χ hχ,swap_pin]

theorem balanced_g {t : A → Bool} {F : Finset A} (h : G.Balanced t F) (x : V) (i : Bool) :
    (G.lift t).g (both F) (x,i) = G.g F x := by
  apply mul_left_cancel₀ (show (G.lift t).Z (both F) ≠ 0 from
    fun he => by simpa [he] using (G.lift t).Z_inv (both F))
  rw [Z_g,G.balanced_Z h,G.balanced_M h,pow_two, mul_assoc (G.Z F) (G.Z F),Z_g,mul_assoc]

end Ising.Data
