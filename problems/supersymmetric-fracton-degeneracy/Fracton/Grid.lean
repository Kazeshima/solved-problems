import Fracton.Frame
import Fracton.Bridge
import Fracton.Perturb

/-! Exact count for selected independent rows, and the general lower bound. -/

noncomputable section
namespace Fracton
open Module

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {n : ℕ}

/-- A partial right inverse. No assumption on the omitted rows is needed. -/
structure DualOn (M N : Matrix I I ℂ) (s : Finset I) : Prop where
  diag : ∀ u ∈ s, (M*N) u u = 1
  off : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (M*N) u v = 0

theorem DualOn.mono {M N : Matrix I I ℂ} {s t : Finset I}
    (h : DualOn M N s) (ht : t ⊆ s) : DualOn M N t :=
  ⟨fun u hu => h.diag u (ht hu),fun u hu v hv => h.off u (ht hu) v (ht hv)⟩

namespace Frame
variable (F : Frame V I n) {M N : Matrix I I ℂ}

def along (M : Matrix I I ℂ) (u : I) :=
  row (fun i => F.vertex i u) (fun i => F.edge M i u)

def grid (M : Matrix I I ℂ) (s : Finset I) := ∑ u ∈ s, F.along M u

def charge (M : Matrix I I ℂ) := F.grid M Finset.univ

theorem linear_charge (M N : Matrix I I ℂ) (t : ℂ) :
    F.charge (t • N - M) = t • F.charge N - F.charge M := by
  have he (i : Fin (n+1)) (u : I) :
      F.edge (t • N - M) i u = t • F.edge N i u - F.edge M i u := by
    simp [edge,combine,Matrix.sub_apply,Matrix.smul_apply,sub_smul,
      Finset.sum_sub_distrib,Finset.smul_sum,smul_smul]
  unfold charge grid along row openSum
  simp only [he,sub_mul,smul_mul_assoc,Finset.sum_sub_distrib,← Finset.smul_sum,
    sub_add_sub_comm,← smul_add]

/-- Full Fock dimension, with one C and one D mode per site. -/
def Full (_F : Frame V I n) : Prop := size V = (4^(n+1))^Fintype.card I

variable [FiniteDimensional ℂ V]

theorem selected {s : Finset I} (h : DualOn M N s) :
    (∀ x, F.grid M s (F.grid M s x) = 0) ∧
    (count (F.grid M s) : ℝ) * (4^(n+1))^s.card = size V * periodic (n+1)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grid,count,rk]
  | @insert u s hu ih =>
    obtain ⟨hn,hc⟩ := ih (h.mono (Finset.subset_insert _ _))
    let c := fun i => F.C i u
    let d := fun i => F.adjusted M N i u (h.diag u (Finset.mem_insert_self _ _))
    have hcc : Pairwise (fun i j => (c i).Separate (c j)) :=
      fun _ _ e => F.cc (Or.inl e)
    have hdd : Pairwise (fun i j => (d i).Separate (d j)) :=
      fun _ _ e => F.adjusted_sep M N (Or.inl e)
    have hcd : ∀ i j, (c i).Separate (d j) := fun _ _ => F.adjusted_vertex M N _ _ _ _ _
    have hcq (i) : (c i).Avoids (F.grid M s) := by
      apply Mode.Avoids.sum
      intro v hv
      have e : u ≠ v := fun eq => hu (eq.symm ▸ hv)
      exact row_avoids (fun j => (F.cc (i := i) (j := j) (Or.inr e)).c)
        (fun j => F.edge_avoids M i j u v)
    have hdq (i) : (d i).Avoids (F.grid M s) := by
      apply Mode.Avoids.sum
      intro v hv
      have e : u ≠ v := fun eq => hu (eq.symm ▸ hv)
      have hm := Finset.mem_insert_of_mem hv (b := u)
      have ho : (M*N) u v = 0 ∧ (M*N) v u = 0 :=
        ⟨h.off _ (Finset.mem_insert_self _ _) _ hm e,
         h.off _ hm _ (Finset.mem_insert_self _ _) e.symm⟩
      exact row_avoids
        (fun j => (F.adjusted_vertex M N j i v u _).symm.c)
        (fun j => (F.adjusted_sep M N (i := i) (j := j)
          (hv := h.diag _ hm) (Or.inr ho)).c)
    have he : F.grid M (insert u s) =
        F.grid M s + row (fun i => (c i).c) (fun i => (d i).c) := by
      unfold grid
      rw [Finset.sum_insert hu,add_comm]
      rfl
    obtain ⟨hn',hc'⟩ := row_count hn c d hcc hdd hcd hcq hdq
    rw [he,Finset.card_insert_of_not_mem hu,pow_succ _ s.card,pow_succ _ s.card]
    refine ⟨hn',?_⟩
    rw [mul_comm (((4:ℝ)^(n+1))^s.card),← mul_assoc,hc',mul_right_comm,hc,mul_assoc]

theorem calibrated {s : Finset I} (hF : F.Full) (h : DualOn M N s) :
    (count (F.grid M s) : ℝ) = periodic (n+1)^s.card *
      (4^(n+1))^(Fintype.card I-s.card) := by
  apply mul_right_cancel₀ (show ((4:ℝ)^(n+1))^s.card ≠ 0 by positivity)
  rw [(F.selected h).2,hF]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ s), mul_comm]

theorem lower [DecidableEq I] (hF : F.Full) (M : Matrix I I ℂ) :
    periodic (n+1)^Fintype.card I ≤ (count (F.charge M) : ℝ) := by
  obtain ⟨t,ht,hle⟩ := perturb M (F.charge M) (F.charge 1)
  let A := t • (1 : Matrix I I ℂ) - M
  have hi : A*A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp ht)
  have he : DualOn A A⁻¹ Finset.univ := by
    constructor
    · intro u _
      rw [hi,Matrix.one_apply_eq]
    · intro u _ v _ h
      rw [hi,Matrix.one_apply_ne h]
  have hx : (count (F.charge A) : ℝ) = periodic (n+1)^Fintype.card I := by
    simpa [charge] using F.calibrated hF he
  rw [← hx]
  unfold A
  rw [F.linear_charge]
  exact_mod_cast hle

end Frame
end Fracton
