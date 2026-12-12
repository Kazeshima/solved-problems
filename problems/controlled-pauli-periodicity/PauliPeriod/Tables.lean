import PauliPeriod.Reflections

/-! A transfer matrix can be encoded by d⁵ indices of dyadic roots. -/

namespace PauliPeriod

noncomputable section

open Matrix

def generator (M : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / M)

theorem root_list {s : Multiset ℂ} {M d : ℕ} (hm : M ≠ 0)
    (l : s.card = d) (h : ∀ z ∈ s, z^M = 1) :
    ∃ b : Fin d → Fin M, s.sum = ∑ i, (generator M)^((b i).val) := by
  subst d
  rw [← Multiset.length_toList,← Multiset.sum_toList]
  have z (i : Fin s.toList.length) : ∃ t : Fin M, (generator M)^t.val = s.toList.get i := by
    have e : s.toList.get i ∈ s := Multiset.mem_toList.mp (List.get_mem _ _)
    haveI : NeZero M := ⟨hm⟩
    obtain ⟨r,lt,q⟩ := (Complex.isPrimitiveRoot_exp M hm).eq_pow_of_pow_eq_one (h _ e)
    exact ⟨⟨r,lt⟩,q⟩
  let b := fun i => Classical.choose (z i)
  have e : (fun i => (generator M)^(b i).val) = s.toList.get :=
    funext fun i => Classical.choose_spec (z i)
  exact ⟨b,by rw [← List.sum_ofFn,e,List.ofFn_get]⟩

abbrev Table (V : Type) [Fintype V] (M : ℕ) := Test V → Fin (Fintype.card V) → Fin M

variable {V : Type} [Fintype V] [DecidableEq V] {M : ℕ}

def decode (w : Table V M) : Test V → ℂ :=
  fun i => ∑ j, (generator M)^(w i j).val

theorem table_card : Fintype.card (Table V M) = M^(Fintype.card V ^ 5) := by
  simp only [Table,Test,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin, ← pow_mul]
  congr 1
  ring

theorem roots_length (A : Matrix V V ℂ) : A.charpoly.roots.card = Fintype.card V := by
  have t := Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly)
  rw [Polynomial.map_id, Matrix.charpoly_natDegree_eq_dim] at t
  exact t.symm

variable [AddCommGroup V] [Module Bit V]
variable {U W : Unitary V} {k n p : ℕ}

theorem ptm_coded (h : Stage (Paulis _) (k+1) U) (s : Regular p U)
    (d : Fintype.card V ≤ 2^n) : ∃ w : Table V (2^(p+n+2)), ptm U = decode w := by
  have l (i : Test V) := root_list (M := 2^(p+n+2)) (by positivity)
    (roots_length _) (probe_roots h s d i)
  refine ⟨fun i => Classical.choose (l i),?_⟩
  funext i
  rw [ptm,Matrix.trace_eq_sum_roots_charpoly]
  exact Classical.choose_spec (l i)

omit [AddCommGroup V] [Module Bit V] in
theorem Proportional.same_conj (h : Proportional U.val W.val) (P : Unitary V) :
    U*P*U⁻¹ = W*P*W⁻¹ := by
  obtain ⟨z,_,e⟩ := h
  apply mul_right_cancel (b := U)
  rw [inv_mul_cancel_right]
  apply Subtype.ext
  simp only [val_mul,e,Matrix.smul_mul,Matrix.mul_smul]
  rw [mul_assoc _ W⁻¹.val,val_cancel,mul_one]

omit [Module Bit V] in
theorem Proportional.same_stage (h : Proportional U.val W.val) :
    Stage (Paulis _) (k+1) U ↔ Stage (Paulis _) (k+1) W := by
  rw [stage_succ,stage_succ]
  simp only [h.same_conj]

end
end PauliPeriod
