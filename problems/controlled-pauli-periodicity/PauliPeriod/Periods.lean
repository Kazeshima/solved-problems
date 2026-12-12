import PauliPeriod.Enumerate
import PauliPeriod.Upper

/-! A finite formula for the projective maximum. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
  {k m n : ℕ} {U W : Unitary V}

omit [Module Bit V] in
theorem Proportional.same_period (h : Proportional U.val W.val) :
    ProjectivePeriod m U ↔ ProjectivePeriod m W := by
  have t (r : ℕ) : Proportional (U^r).val (W^r).val := by
    obtain ⟨z,l,e⟩ := h
    exact ⟨z^r,pow_ne_zero _ l,by rw [val_pow,e,smul_pow,val_pow]⟩
  have e (r : ℕ) : ProjectivePauli (U^r) ↔ ProjectivePauli (W^r) :=
    ⟨fun ⟨P,b,g⟩ => ⟨P,b,(t r).symm.trans g⟩,fun ⟨P,b,g⟩ => ⟨P,b,(t r).trans g⟩⟩
  simp only [ProjectivePeriod,e]

def phasePass (m : ℕ) (v : V) (T : Table V (2^(k+2))) :=
  ∃ h : representative v T ∈ Unitary V,
    let g : Unitary V := ⟨representative v T,h⟩
    Level (Paulis _) (k+2) g ∧ ProjectivePeriod m g

def periods (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (n k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+(k+2)+1)).filter
    (fun m => ∃ (v : V) (T : Table V (2^(k+2))), phasePass m v T)

theorem mem_periods (d : Fintype.card V ≤ 2^n) :
    m ∈ periods V n k ↔ ∃ U : Unitary V, Level (Paulis _) (k+2) U ∧ ProjectivePeriod m U := by
  classical
  rw [periods,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨_,v,T,h,g⟩
    exact ⟨_,g⟩
  · rintro ⟨U,h,t⟩
    obtain ⟨v,T,q,p⟩ := finite_at_level (k := k) h.2
    let W : Unitary V := ⟨representative v T,q⟩
    have a : Proportional W.val U.val := p
    exact ⟨Nat.lt_succ_of_le (projective_upper d (by omega) h t),
      v,T,q,level_succ.mpr (a.same_stage.mpr h.2),a.same_period.mpr t⟩

def optimumPeriod (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module Bit V]
    (n k : ℕ) :=
  if h : (periods V n k).Nonempty then (periods V n k).max' h else 0

theorem periods_nonempty (d : Fintype.card V ≤ 2^n) : (periods V n k).Nonempty := by
  have p := (Paulis V).one_mem
  refine ⟨0,(mem_periods d).mpr ⟨1,level_succ.mpr (pauli_up p),?_,by simp⟩⟩
  rw [one_pow]
  exact pauli_projective p

theorem period_spec (d : Fintype.card V ≤ 2^n) :
    (∃ U : Unitary V, Level (Paulis _) (k+2) U ∧ ProjectivePeriod (optimumPeriod V n k) U) ∧
      ∀ m (U : Unitary V), Level (Paulis _) (k+2) U →
        ProjectivePeriod m U → m ≤ optimumPeriod V n k := by
  rw [optimumPeriod,dif_pos (periods_nonempty d)]
  exact ⟨(mem_periods d).mp (Finset.max'_mem _ _),
    fun m U h p => Finset.le_max' _ m ((mem_periods d).mpr ⟨U,h,p⟩)⟩

end
end PauliPeriod
