import SmallCoupling.Higher

/-! Ordered singular values by the variational principle. Indices start at one. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

def LargeOn (a : Op V) (r : ℝ) (W : Submodule ℂ V) : Prop :=
  ∀ v ∈ W, r * ‖v‖ ≤ ‖a v‖

def Expands (a : Op V) (r : ℝ) (k : ℕ) : Prop :=
  ∃ W : Submodule ℂ V, finrank ℂ W = k ∧ LargeOn a r W

/-- kth smallest singular value. -/
def low (a : Op V) (k : ℕ) := sInf {r | Many a r k}

/-- kth largest singular value. -/
def high (a : Op V) (k : ℕ) := sSup {r | Expands a r k}

variable [FiniteDimensional ℂ V] {k : ℕ} {a : Op V} {r : ℝ}

theorem some_mem {W : Submodule ℂ V} (h : 0 < finrank ℂ W) :
    ∃ x ∈ W, 0 < ‖x‖ := by
  haveI : Nontrivial W := finrank_pos_iff.mp h
  obtain ⟨x,hx⟩ := exists_ne (0:W)
  exact ⟨x,x.property,norm_pos_iff.mpr (fun e => hx (Subtype.ext e))⟩

theorem Many.nonnegative (h : Many a r k) (p : 0 < k) : 0 ≤ r := by
  obtain ⟨W,t,f⟩ := h
  obtain ⟨x,hx,h⟩ := some_mem (t.symm ▸ p)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (f x hx)) h

theorem Expands.upper (h : Expands a r k) (p : 0 < k) : r ≤ ‖a‖ := by
  obtain ⟨W,t,f⟩ := h
  obtain ⟨x,hx,h⟩ := some_mem (t.symm ▸ p)
  exact le_of_mul_le_mul_right ((f x hx).trans (a.le_opNorm _)) h

theorem Many.bound (h : Many a r k) (p : 0 < k) : low a k ≤ r :=
  csInf_le ⟨0,fun _ e => Many.nonnegative e p⟩ h

theorem Expands.bound (h : Expands a r k) (p : 0 < k) : r ≤ high a k :=
  le_csSup ⟨‖a‖,fun _ e => Expands.upper e p⟩ h

theorem low_nonneg (a : Op V) (p : 0 < k) : 0 ≤ low a k :=
  Real.sInf_nonneg (fun _ h => Many.nonnegative h p)

theorem subspace_size (d : k ≤ finrank ℂ V) :
    ∃ W : Submodule ℂ V, finrank ℂ W = k := by
  let i := Fin.castLEEmb d
  have t := (finBasis ℂ V).linearIndependent.comp i i.injective
  exact ⟨_,(finrank_span_eq_card t).trans (Fintype.card_fin _)⟩

theorem many_nonempty (a : Op V) (d : k ≤ finrank ℂ V) :
    {r | Many a r k}.Nonempty := by
  obtain ⟨W,h⟩ := subspace_size d
  exact ⟨‖a‖,W,h,fun v _ => a.le_opNorm v⟩

theorem expands_nonempty (a : Op V) (d : k ≤ finrank ℂ V) :
    {r | Expands a r k}.Nonempty := by
  obtain ⟨W,h⟩ := subspace_size d
  exact ⟨0,W,h,fun v _ => by rw [zero_mul]; exact norm_nonneg _⟩

theorem high_nonneg (a : Op V) (p : 0 < k) (d : k ≤ finrank ℂ V) : 0 ≤ high a k := by
  obtain ⟨W,h⟩ := subspace_size d
  exact Expands.bound ⟨W,h,fun v _ => by rw [zero_mul]; exact norm_nonneg _⟩ p

theorem many_of_lt (d : k ≤ finrank ℂ V) (h : low a k < r) : Many a r k := by
  obtain ⟨t,⟨W,w,b⟩,e⟩ := exists_lt_of_csInf_lt (many_nonempty a d) h
  exact ⟨W,w,fun x hx => (b x hx).trans (mul_le_mul_of_nonneg_right e.le (norm_nonneg _))⟩

theorem expands_of_lt (d : k ≤ finrank ℂ V) (h : r < high a k) : Expands a r k := by
  obtain ⟨t,⟨W,w,b⟩,e⟩ := exists_lt_of_lt_csSup (expands_nonempty a d) h
  exact ⟨W,w,fun x hx => (mul_le_mul_of_nonneg_right e.le (norm_nonneg _)).trans (b x hx)⟩

end SmallCoupling
