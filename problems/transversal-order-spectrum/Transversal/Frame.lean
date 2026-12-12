import Transversal.Moments
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Select a nonsingular affine evaluation matrix from one support, padding by
Hamming neighbours of a chosen origin if the support has deficient rank.
The padded case is visible in the matrix and is easy to discard at large
determinants.
-/

open Finset Submodule
noncomputable section

namespace Transversal

variable {n : ℕ}

def row (x : Word n) : Coord n → ℝ := fun i => feature i x

def bit : Coord n → Word n → ℤ
  | none, _ => 1
  | some i, x => if x i then 1 else 0

def binary (X : Coord n → Word n) : Matrix (Coord n) (Coord n) ℤ :=
  Matrix.of (fun i j => bit j (X i))

@[simp] theorem bit_real (i : Coord n) (x : Word n) : (bit i x : ℝ) = feature i x := by
  cases i with
  | none => simp [bit, feature]
  | some j => cases h : x j <;> simp [bit,feature,h]

theorem row_injective : Function.Injective (row (n := n)) := by
  intro x y he
  funext i
  have h := congrFun he (some i)
  cases hx : x i <;> cases hy : y i <;> simp_all [row,feature]

private def neighbour (x : Word n) (j : Fin n) : Word n :=
  Function.update x j (!(x j))

private theorem near (x : Word n) (j : Fin n) : (changed (neighbour x j) x).card = 1 := by
  have he : changed (neighbour x j) x = {j} := by
    ext i
    by_cases h : i = j
    · subst i
      cases hj : x j <;> simp [neighbour,hj]
    · simp [neighbour, h]
  rw [he,card_singleton]

private theorem span_neighbours (x : Word n) (t : Set (Coord n → ℝ))
    (h0 : row x ∈ t) (h1 : ∀ i, row (neighbour x i) ∈ t) :
    ⊤ ≤ span ℝ t := by
  let W := span ℝ t
  have hx : row x ∈ W := subset_span h0
  have hi : ∀ i : Fin n, Pi.single (some i) (1:ℝ) ∈ W := by
    intro i
    have hn : row (neighbour x i) ∈ W := subset_span (h1 i)
    cases h : x i
    · have he : Pi.single (some i) (1:ℝ) = row (neighbour x i) - row x := by
        funext j
        cases j with
        | none => simp [row,feature]
        | some k =>
          by_cases hki : k = i
          · subst k
            simp [row,feature,neighbour,h]
          · simp [row,feature,neighbour,hki,Pi.single_apply]
      exact he.symm ▸ W.sub_mem hn hx
    · have he : Pi.single (some i) (1:ℝ) = row x - row (neighbour x i) := by
        funext j
        cases j with
        | none => simp [row,feature]
        | some k =>
          by_cases hki : k = i
          · subst k
            simp [row,feature,neighbour,h]
          · simp [row,feature,neighbour,hki,Pi.single_apply]
      exact he.symm ▸ W.sub_mem hx hn
  have hz : ∀ f : Coord n → ℝ, f none = 0 → f ∈ W := by
    intro f hf
    rw [← (Pi.basisFun ℝ (Coord n)).sum_repr f]
    apply W.sum_mem
    intro i _
    rw [Pi.basisFun_repr,Pi.basisFun_apply]
    cases i with
    | none => simp [hf]
    | some j => exact W.smul_mem _ (hi j)
  rw [← (Pi.basisFun ℝ (Coord n)).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  cases i with
  | some j => exact hi j
  | none =>
    have h := hz (row x - Pi.single none 1) (by simp [row,feature])
    simpa using W.sub_mem hx h

private def linearEval (c : Coord n → ℝ) : (Coord n → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun v => dotProduct c v
  map_add' := dotProduct_add c
  map_smul' := fun a v => dotProduct_smul a c v

/-- A square evaluation matrix, with enough genuine support rows to test all
affine relations on the support. Any extra rows have distance one to an origin. -/
structure Frame (u : State n) (X : Coord n → Word n) : Prop where
  independent : LinearIndependent ℝ (fun i => row (X i))
  spans : ∀ c : Coord n → ℝ, (∀ i, X i ∈ supp u → affine c (X i) = 0) →
    ∀ x ∈ supp u, affine c x = 0
  padding : ∀ i, X i ∉ supp u → ∃ j, (changed (X i) (X j)).card = 1

theorem supp_nonempty {u : State n} (hu : innerC u u = 1) : (supp u).Nonempty := by
  by_contra he
  have hz : ∀ x, u x = 0 := by
    intro x
    by_contra hx
    exact he ⟨x,mem_supp.mpr hx⟩
  simp [innerC,hz] at hu

theorem frame_exists {u : State n} (hu : innerC u u = 1) :
    ∃ X : Coord n → Word n, Frame u X := by
  classical
  obtain ⟨x0,hx0⟩ := supp_nonempty hu
  let S := row '' (↑(supp u) : Set (Word n))
  have hs : {row x0} ⊆ S := Set.singleton_subset_iff.mpr ⟨x0,hx0,rfl⟩
  have hne : row x0 ≠ 0 := by
    intro he
    have he0 := congrFun he none
    simp [row,feature] at he0
  have hli := LinearIndepOn.id_singleton ℝ hne
  let R := hli.extend hs
  have hR : LinearIndepOn ℝ id R := hli.linearIndepOn_extend hs
  let T := R ∪ Set.range (fun j => row (neighbour x0 j))
  have hr : R ⊆ T := Set.subset_union_left
  have hxR : row x0 ∈ R := hli.subset_extend hs (by simp)
  have ht : ⊤ ≤ span ℝ T :=
    span_neighbours x0 T (hr hxR) (fun j => Or.inr ⟨j,rfl⟩)
  let b := Basis.extendLe hR hr ht
  let e := b.indexEquiv (Pi.basisFun ℝ (Coord n))
  let B := b.reindex e
  have hBr : R ⊆ Set.range B := by
    rw [show Set.range B = Set.range b from b.range_reindex e]
    exact Basis.subset_extendLe hR hr ht
  have hBt : Set.range B ⊆ T := by
    rw [show Set.range B = Set.range b from b.range_reindex e]
    exact Basis.extendLe_subset hR hr ht
  have hword : ∀ i, ∃ x, row x = B i := by
    intro i
    rcases hBt (Set.mem_range_self i) with h | ⟨j,hj⟩
    · obtain ⟨x,_,hx⟩ := hli.extend_subset hs h
      exact ⟨x,hx⟩
    · exact ⟨neighbour x0 j, hj⟩
  choose X hX using hword
  refine ⟨X, ?_, ?_, ?_⟩
  · simp_rw [hX]
    exact B.linearIndependent
  · intro c hc x hx
    have hk : span ℝ R ≤ LinearMap.ker (linearEval c) := by
      apply span_le.mpr
      intro v hv
      obtain ⟨i,hi⟩ := hBr hv
      obtain ⟨y,hy,hyv⟩ := hli.extend_subset hs hv
      have hyi : X i = y := row_injective ((hX i).trans (hi.trans hyv.symm))
      subst v
      rw [← hX i]
      exact hc i (hyi.symm ▸ hy)
    exact hk (hli.subset_span_extend hs (show row x ∈ S from ⟨x,hx,rfl⟩))
  · intro i hi
    rcases hBt (Set.mem_range_self i) with h | ⟨j,hj⟩
    · obtain ⟨x,hx,hxi⟩ := hli.extend_subset hs h
      exact (hi (row_injective ((hX i).trans hxi.symm) |>.symm ▸ hx)).elim
    · obtain ⟨k,hk⟩ := hBr hxR
      refine ⟨k,?_⟩
      rw [show X i = neighbour x0 j from row_injective ((hX i).trans hj.symm),
          show X k = x0 from row_injective ((hX k).trans hk)]
      exact near x0 j

namespace Frame

variable {u : State n} {X : Coord n → Word n}

private theorem unit (h : Frame u X) :
    IsUnit ((Int.castRingHom ℝ).mapMatrix (binary X)) := by
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  have he : ((Int.castRingHom ℝ).mapMatrix (binary X)).row = fun i => row (X i) := by
    funext i j
    exact bit_real _ _
  rw [he]
  exact h.independent

theorem det_ne_zero (h : Frame u X) : (binary X).det ≠ 0 := by
  intro hz
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp h.unit).ne_zero
  rw [← RingHom.map_det,hz,map_zero] at hd
  exact hd rfl

theorem full (h : Frame u X) (far : ∀ i j, (changed (X i) (X j)).card ≠ 1) :
    Full u := by
  intro c hc
  apply Matrix.mulVec_injective_of_isUnit h.unit
  rw [Matrix.mulVec_zero]
  funext i
  have hm : X i ∈ supp u := by
    by_contra hn
    obtain ⟨j,hj⟩ := h.padding i hn
    exact far i j hj
  change dotProduct (fun j => (bit j (X i) : ℝ)) c = 0
  simp_rw [bit_real]
  rw [dotProduct_comm]
  exact hc _ hm

end Frame
end Transversal
