import PauliPeriod.Shear
import PauliPeriod.Belt

/-! Exact third level and literal Pauli periods of the target permutations. -/

namespace PauliPeriod

theorem affine_z (m j : ℕ) : Aff (fun x : Reg m => z x j) := by
  by_cases h : 0 < j ∧ j ≤ m
  · simp only [z,h,↓reduceDIte]
    exact aff_additive fun _ _ => rfl
  · simp only [z,h,↓reduceDIte]
    exact aff_const _

theorem affine_a (m j : ℕ) : Aff (fun x : Reg m => a x j) := by
  by_cases h : 0 < j ∧ j ≤ m
  · simp only [a,h,↓reduceDIte]
    exact aff_additive fun _ _ => rfl
  · simp only [a,h,↓reduceDIte]
    exact affine_z _ _

theorem quad_f (m : ℕ) : Quad (f (m := m)) := by
  apply Quad.fn
  rintro (i|i|i)
  · exact (affine_z m i.val).toQuad
  · exact (affine_a m i.val).smul (affine_z m (m-i.val))
  · exact (aff_additive (p := fun x : Reg m => x (.inr (.inl i.castSucc)))
      (fun _ _ => rfl)).smul (affine_a m i.val)

theorem non_aff_f {m : ℕ} (h : 2 ≤ m) : ¬ Aff (f (m := m)) := by
  intro u
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨0,by omega⟩
  let p : Wire m := .inr (.inl i.castSucc)
  let t : Wire m := .inr (.inr j)
  let x : Reg m := fun q => if q = p then 1 else 0
  let y : Reg m := fun q => if q = t then 1 else 0
  have E := congrFun (u x y 0) (.inr (.inr i))
  have a1 (b : Reg m) : f b (.inr (.inr i)) = b p * b t := by
    change b p * a b (0+1) = _
    rw [a_succ b (show 0 < m by omega)]
  simp only [inc, Pi.sub_apply, zero_add, a1, Pi.add_apply] at E
  simp [x, y, p, t] at E

theorem exact_main {m : ℕ} (h : 2 ≤ m) :
    ExactLevel (pauli _) 3 (Mon.pure (mainGate m)) := by
  simp only [ExactLevel,level_succ]
  exact ⟨pair_three (quad_f m), fun e => non_aff_f h (pair_aff e)⟩

theorem period_main (m : ℕ) :
    Period (pauli _) (1+height m+m) (Mon.pure (mainGate m)) := by
  rw [show 1+height m+m = height m+m+1 by omega, period_succ,
    ← map_pow, ← map_pow, pure_pauli, pure_pauli]
  constructor
  · rw [show height m+m+1 = 1+height m+m by omega]
    exact ⟨_,counter_tick m⟩
  · rintro ⟨d,h⟩
    apply counter_nontrivial m
    unfold clock
    rw [show 1+height m+m = height m+m+1 by omega,pow_succ,pow_mul,sq]
    ext x : 1
    rw [Equiv.Perm.mul_apply, h, h, twice_right, Equiv.Perm.one_apply]

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem quad_wiring {F : V → V} (h : Quad F) : Quad (combo (wiring F)) := by
  have I : Aff (fun x : Bit × Bank V => x) := aff_id
  exact (((aff_const 1).add I.fst).smul I.snd.snd.snd.snd).pair
    ((I.snd.fst.pre h).pair (I.snd.snd.fst.toQuad.pair
      (I.fst.smul I.snd.snd.snd.fst)))

theorem exact_switch [Nontrivial V] {F : V → V} (h : Quad F) :
    ExactLevel (pauli _) 3 (Mon.pure (switch F)) := by
  rw [switch_select]
  simp only [ExactLevel,level_succ]
  refine ⟨select_three (quad_wiring h),fun e => ?_⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have w := congrArg Prod.fst (select_delta e (0,0,0,v) 0)
  simp [wiring] at w
  exact hv w

theorem period_switch [Nontrivial V] (F : V → V) :
    Period (pauli _) 3 (Mon.pure (switch F)) := by
  rw [period_succ,← map_pow, ← map_pow, pure_pauli]
  exact ⟨⟨0,fun x => by rw [show 2^3 = 8 by decide, switch_eighth, Equiv.Perm.one_apply,
    add_zero]⟩,fun h => fourth_nonconstant F ((pure_pauli _).mp h)⟩

variable (R : V →ₗ[Bit] V)

theorem exact_halves [Nontrivial V] :
    ExactLevel (pauli _) 3 (Mon.pure (selectGate (halves R))) := by
  have I : Aff (fun x : Bit × V × V => x) := aff_id
  have J := aff_additive (p := R) (map_add R)
  simp only [ExactLevel,level_succ]
  refine ⟨select_three ((I.fst.smul (J.comp I.snd.snd)).pair
    (((aff_const 1).add I.fst).smul I.snd.fst)), fun e => ?_⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have w := congrArg Prod.snd (select_delta e (v,0) 0)
  simp [halves] at w
  exact hv w

theorem period_halves [Nontrivial V] :
    Period (pauli _) 2 (Mon.pure (selectGate (halves R))) := by
  rw [period_succ,← map_pow, ← map_pow, pure_pauli]
  exact ⟨⟨0,fun x => by rw [show 2^2 = 4 by decide, half_fourth, Equiv.Perm.one_apply,
    add_zero]⟩,fun h => half_nonconstant R ((pure_pauli _).mp h)⟩

end PauliPeriod
