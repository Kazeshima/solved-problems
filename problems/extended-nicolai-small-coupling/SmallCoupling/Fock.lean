import SmallCoupling.Doubling
import Mathlib.Data.Fintype.Option

/-! Full finite CAR representations, including periodic chains of every positive length. -/

noncomputable section
namespace SmallCoupling.Fock
open Module

structure Full (I : Type) [Fintype I] where
  V : Type
  [norm : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  [comp : CompleteSpace V]
  mode : I → Op V
  mm : ∀ i j, ac (mode i) (mode j) = 0
  md : ∀ i, ac (mode i) (star (mode i)) = 1
  diff : ∀ i j, i ≠ j → ac (mode i) (star (mode j)) = 0
  full : finrank ℂ V = 2^Fintype.card I

attribute [instance] Full.norm Full.ip Full.finite Full.comp

namespace Full

variable {I J : Type} [Fintype I] [Fintype J]

instance (O : Full I) : Nontrivial O.V :=
  nontrivial_of_finrank_pos (R := ℂ) (by rw [O.full]; positivity)

private def empty : Full PEmpty where
  V := ℂ
  mode := PEmpty.elim
  mm := fun i => PEmpty.elim i
  md := fun i => PEmpty.elim i
  diff := fun i => PEmpty.elim i
  full := by simp

private def relabel (O : Full I) (e : I ≃ J) : Full J where
  V := O.V
  mode j := O.mode (e.symm j)
  mm _ _ := O.mm _ _
  md _ := O.md _
  diff i j h := O.diff _ _ (fun t => h (e.symm.injective t))
  full := by rw [← Fintype.card_congr e]; exact O.full

private def enlarge (O : Full I) : Full (Option I) where
  V := Two O.V
  mode := fun i => match i with
    | none => front
    | some j => lift (O.mode j)
  mm := by
    rintro (_|i) (_|j)
    · exact front_nil
    · exact front_lift _
    · exact (ac_symm _ _).trans (front_lift _)
    · exact lift_ac (O.mm _ _)
  md := by
    rintro (_|i)
    · exact front_car
    · exact lift_car (O.md _)
  diff := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · change ac front (star (lift (O.mode j))) = 0
      rw [star_lift,front_lift]
    · exact lift_star_front _
    · change ac (lift (O.mode i)) (star (lift (O.mode j))) = 0
      rw [star_lift]
      exact lift_ac (O.diff i j (fun e => h (congrArg some e)))
  full := by
    have d : finrank ℂ (Two O.V) = finrank ℂ (O.V × O.V) :=
      (WithLp.linearEquiv 2 ℂ (O.V × O.V)).finrank_eq
    rw [d,finrank_prod,O.full,Fintype.card_option,pow_succ,mul_two]

theorem exists_full (I : Type) [Fintype I] : Nonempty (Full I) := by
  exact Fintype.induction_empty_option (P := fun J _ => Nonempty (Full J))
    (fun A _ _ e h => by
      letI : Fintype A := Fintype.ofEquiv _ e.symm
      exact h.map (fun O => relabel O e)) ⟨empty⟩
    (fun _ _ h => h.map enlarge) I

variable {n : ℕ} [NeZero n] (O : Full (ZMod n ⊕ ZMod n))

def chain : Chain n O.V where
  x i := O.mode (.inl i)
  h i := O.mode (.inr i)
  xx _ _ := O.mm _ _
  hh _ _ := O.mm _ _
  xh _ _ := O.mm _ _
  xd i j := by
    split_ifs with h
    · subst i; exact O.md _
    · exact O.diff _ _ (by simpa using h)
  hd i j := by
    split_ifs with h
    · subst i; exact O.md _
    · exact O.diff _ _ (by simpa using h)
  xhd _ _ := O.diff _ _ (by simp)

theorem chain_full : finrank ℂ O.V = 4^n := by
  rw [O.full,Fintype.card_sum,ZMod.card,← two_mul,pow_mul]
  norm_num

end Full
end SmallCoupling.Fock
