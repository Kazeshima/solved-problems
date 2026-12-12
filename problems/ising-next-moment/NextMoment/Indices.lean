import NextMoment.Repeated
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Sigma

/-! Realizing a general multi-index by a finite set of labelled occurrences. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {m : V →₀ ℕ} {a u v : V} {U T : Finset V}

theorem multi_pos (m : V →₀ ℕ) : 0 < multi m :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem index_degree (S : Finset A) : (index l S).degree = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [index]
  | insert i S hi ih =>
    rw [index,sum_insert hi,Finsupp.degree_add,Finsupp.degree_single,card_insert_of_not_mem hi,
      add_comm,← ih]
    rfl

theorem supp_one (m : V →₀ ℕ) (u : V) :
    (m + Finsupp.single u 1).support = insert u m.support := by
  ext i
  by_cases he : i = u
  · simp [he,Finsupp.mem_support_iff]
  · simp [Finsupp.mem_support_iff,Finsupp.single_apply,he,Ne.symm he]

theorem index_support (S : Finset A) : (index l S).support = S.image l := by
  induction S using Finset.induction_on with
  | empty => simp [index]
  | insert i S hi ih =>
    rw [index,sum_insert hi,add_comm,supp_one,image_insert,← ih]
    rfl

theorem plain_value (T : Finset V) (u : V) : index id T u = if u ∈ T then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp [index]
  | insert i T hi ih =>
    have he : index id (insert i T) = Finsupp.single i 1 + index id T := sum_insert hi
    rw [he,Finsupp.add_apply,Finsupp.single_apply,ih]
    by_cases h : i = u
    · subst i
      simp [hi]
    · simp [h,Ne.symm h]

theorem plain_support (T : Finset V) : (index id T).support = T := by
  rw [index_support,image_id]

theorem plain_multi (T : Finset V) : multi (index id T) = 1 := by
  apply prod_eq_one
  intro i _
  by_cases hi : i ∈ T <;> simp [plain_value,hi]

abbrev Copies (m : V →₀ ℕ) := (v : V) × Fin (m v)

theorem index_copies (m : V →₀ ℕ) (a : V) :
    index (fun i : Option (Copies m) => i.elim a Sigma.fst) (univ.image some) = m := by
  rw [index,sum_image (show Function.Injective (some (α := Copies m)) from
    fun _ _ h => Option.some.inj h).injOn,Fintype.sum_sigma]
  conv_rhs => rw [← m.sum_single,Finsupp.sum_fintype _ _ (by simp)]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Fin (m i), Finsupp.single i (1 : ℕ)) = Finsupp.single i (m i)
  rw [sum_const,card_univ,Fintype.card_fin,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem slots_of_index (m : V →₀ ℕ) (a : V) :
    ∃ (l : Option (Copies m) → V) (T : Finset (Option (Copies m))),
      l none = a ∧ none ∉ T ∧ index l T = m := by
  exact ⟨_,_,rfl,by simp,index_copies m a⟩

end
end NextMoment
