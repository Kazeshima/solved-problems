import WernerHolevo

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-- The number of positions occupied in a row. -/
def width {V : Type} [Fintype V] (f : V → ℂ) : ℕ :=
  ∑ b, if f b ≠ 0 then 1 else 0

def Sparse {V : Type} [Fintype V] (d : ℕ) (M : Mat V) : Prop :=
  ∀ a, width (M a) ≤ d

/-- Require symmetry, unitarity, and the support bound on the same minimizing
    family. All weights are fixed by the equality theorem. -/
def Achieves (n d : ℕ) : Prop :=
  ∃ U : Fin (target n) → Operator n,
    (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ (U i)ᵀ = U i ∧ Sparse d (U i)) ∧
    ∀ X, mixture (fun _ => ((target n:ℕ) : ℂ)⁻¹) U X = channel X

def Witness (V : Type) [Fintype V] (d : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R), ∃ T : Table V R,
    (∀ r, Sparse d (T.entry r)) ∧
    (∀ a b, T.covers a b) ∧ 2 * Fintype.card R = Fintype.card V * (Fintype.card V + 1)

variable {n d e : ℕ} {V W R : Type} [Fintype V] [Fintype W] [Fintype R]

theorem width_card (f : V → ℂ) :
    width f = (univ.filter fun b => f b ≠ 0).card := by
  unfold width
  rw [← sum_filter]
  simp

theorem width_comp (f : V → ℂ) (e : W ≃ V) :
    width (f ∘ e) = width f := by
  exact e.sum_comp (fun b => if f b ≠ 0 then 1 else 0)

theorem sparse_single {f : V → ℂ} (b : V) (h : ∀ c, c ≠ b → f c = 0) : width f ≤ 1 := by
  rw [width,sum_eq_single b]
  · split <;> omega
  · intro c _ hc
    simp [h c hc]
  simp

theorem Sparse.mono {M : Mat V} (h : Sparse d M) (he : d ≤ e) : Sparse e M :=
  fun a => (h a).trans he

theorem Witness.mono (h : Witness V d) (he : d ≤ e) : Witness V e := by
  obtain ⟨R,_,T,hs,hh,hc⟩ := h
  exact ⟨R,inferInstance,T,fun i => (hs i).mono he,hh,hc⟩

theorem Achieves.mono (h : Achieves n d) (he : d ≤ e) : Achieves n e := by
  obtain ⟨U,hu,h⟩ := h
  exact ⟨U,fun i => ⟨(hu i).1,(hu i).2.1,(hu i).2.2.mono he⟩,h⟩

theorem Witness.congr (h : Witness V d) (e : W ≃ V) : Witness W d := by
  obtain ⟨R,_,T,hs,hT,hc⟩ := h
  let U : Table W R := {
    entry := fun r a b => T.entry r (e a) (e b)
    covers := fun a b => T.covers (e a) (e b)
    good := fun r => {
      symm := fun _ _ => (T.good r).symm _ _
      gram := by
        intro a c
        rw [e.sum_comp (fun b => T.entry r (e a) b * conj (T.entry r (e c) b)),
          (T.good r).gram]
        simp
    }
    coeff := by
      intro a b c d
      rw [T.coeff, Fintype.card_congr e]
      simp [pair]
  }
  refine ⟨R, inferInstance, U, ?_, fun _ _ => hT _ _, by rwa [Fintype.card_congr e]⟩
  intro i a
  rw [show (U.entry i a) = T.entry i (e a) ∘ e from rfl, width_comp]
  exact hs i (e a)

theorem Witness.achieves (hn : 0 < n) (h : Witness (Fin n) d) : Achieves n d := by
  obtain ⟨R,_,T,hs,hT,hc⟩ := h
  rw [Fintype.card_fin] at hc
  have he : Fintype.card (Fin (target n)) = Fintype.card R := by
    rw [Fintype.card_fin,target,← hc]
    omega
  let e := Fintype.equivOfCardEq he
  let U (i) := Matrix.of (T.entry (e i))
  refine ⟨U,?_,(implements_iff _ _).mpr ?_⟩
  · intro i
    refine ⟨(T.good (e i)).unitary,?_,hs (e i)⟩
    ext a b
    exact (T.good (e i)).symm b a
  intro a b c d
  have hg := T.coeff a b c d
  rw [pick_yes (hT a b),mul_one,Fintype.card_fin] at hg
  rw [Fintype.card_fin] at he
  have hv : 2 * ((target n : ℕ) : ℂ) = n*((n:ℂ)+1) := by
    rw [he]
    exact_mod_cast hc
  have ht : 0 < target n := by
    rw [he]
    have hn' : 0 < n*(n+1) := by positivity
    omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn'' : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have ht' : (target n : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [amplitude,U,Matrix.of_apply,mul_assoc,← mul_sum]
  rw [e.sum_comp (fun i => T.entry i a b * conj (T.entry i c d))]
  field_simp
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  linear_combination ((n:ℂ)+1) * hg - pair a b c d * hv

end SparseWH
