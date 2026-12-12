import FiniteCoupling.Acyclic

/-! Spectral counting in two successive halves of each positive level.
In a width-two strip the first projector keeps m ≥ 1 and the second keeps
even k. Particle–hole and supersymmetry exchange the respective halves. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q : Op V}

def kept (P : Op V) := ker (1-P)

omit [FiniteDimensional ℂ V] in
theorem mem_kept {P : Op V} {x : V} : x ∈ kept P ↔ P x = x := by
  rw [kept,mem_ker,sub_apply,End.one_apply,sub_eq_zero,eq_comm]

/-- On S a projector P and a one-to-one operator T interchanging its
two eigenspaces give the exact factor two, including zero-dimensional S. -/
theorem paired (S : Submodule ℂ V) (P T : Op V)
    (hp : ∀ x, P (P x) = P x) (hi : ∀ x ∈ S, P x ∈ S)
    (ht : ∀ x ∈ S, T x ∈ S) (hj : ∀ x ∈ S, T x = 0 → x = 0)
    (he : ∀ x, P (T x) = T x - T (P x)) :
    finrank ℂ S = 2 * finrank ℂ ↥(S ⊓ kept P) := by
  have eq : S.map P = S ⊓ kept P := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hi _ hy,mem_kept.mpr (hp y)⟩
    · intro h
      exact ⟨x,h.1,mem_kept.mp h.2⟩
  have bound (A B : Submodule ℂ V) (h : A ≤ S) (he : ∀ x ∈ A, T x ∈ B) :
      finrank ℂ A ≤ finrank ℂ B := by
    have hz : A ⊓ ker T = ⊥ := by
      exact eq_bot_iff.mpr (fun x hx => hj x (h hx.1) hx.2)
    have hdim := dim_map A T
    rw [hz,finrank_bot,add_zero] at hdim
    rw [← hdim]
    exact finrank_mono (map_le_iff_le_comap.mpr (fun x hx => he _ hx))
  have card : finrank ℂ ↥(S ⊓ ker P) = finrank ℂ ↥(S ⊓ kept P) := by
    apply le_antisymm
    · apply bound _ _ inf_le_left
      intro x hx
      exact ⟨ht _ hx.1,mem_kept.mpr (by rw [he,mem_ker.mp hx.2,map_zero,sub_zero])⟩
    · apply bound _ _ inf_le_left
      intro x hx
      exact ⟨ht _ hx.1,mem_ker.mpr (by rw [he,mem_kept.mp hx.2,sub_self])⟩
  rw [← dim_map S P,eq,card,two_mul]

/-- The projectors need no choice of orthonormal basis. The particle–hole
operator C here is linear, as obtained on real site modes by Fock complementation. -/
structure Halves (q P R C : Op V) : Prop where
  nil : q*q = 0
  fst : ∀ x, P (P x) = P x
  snd : ∀ x, R (R x) = R x
  commute : ∀ x, P (R x) = R (P x)
  pH : ∀ x, P (ham q x) = ham q (P x)
  rH : ∀ x, R (ham q x) = ham q (R x)
  cH : ∀ x, C (ham q x) = ham q (C x)
  cinj : ∀ x, C x = 0 → x = 0
  flip : ∀ x, P (C x) = C x - C (P x)
  stable : ∀ x, P ((q + star q) x) = (q + star q) (P x)
  toggle : ∀ x, R ((q + star q) x) = (q + star q) x - (q + star q) (R x)

variable {P R C : Op V}

theorem Halves.count (s : Halves q P R C) {E : ℝ} (he : E ≠ 0) :
    finrank ℂ (Level (ham q) E) =
      4 * finrank ℂ ↥((Level (ham q) E ⊓ kept P) ⊓ kept R) := by
  let L := Level (ham q) E
  let W := L ⊓ kept P
  have invariant (T : Op V) (h : ∀ x, T (ham q x) = ham q (T x)) (x : V) (hx : x ∈ L) :
      T x ∈ L := by
    change T x ∈ Level (ham q) E
    rw [mem_level,← h,mem_level.mp hx,map_smul]
  have first := paired L P C s.fst (invariant P s.pH) (invariant C s.cH)
    (fun x _ => s.cinj x) s.flip
  have rh (x : V) (hx : x ∈ W) : R x ∈ W :=
    ⟨invariant R s.rH x hx.1,mem_kept.mpr (by rw [s.commute,mem_kept.mp hx.2])⟩
  have qh (x : V) (hx : x ∈ W) : (q + star q) x ∈ W := by
    obtain ⟨a,b⟩ := preserve s.nil hx.1
    exact ⟨L.add_mem a b,mem_kept.mpr (by rw [s.stable,mem_kept.mp hx.2])⟩
  have qinj (x : V) (hx : x ∈ W) (hz : (q + star q) x = 0) : x = 0 := by
    have hsq : (q + star q) ((q + star q) x) = ham q x := by
      simp [ham,nil_apply s.nil,nil_apply (star_nil s.nil),add_comm]
    rw [hz,map_zero,mem_level.mp hx.1] at hsq
    exact (smul_eq_zero.mp hsq.symm).resolve_left (by exact_mod_cast he)
  have second := paired W R (q + star q) s.snd rh qh qinj s.toggle
  rw [first,second,← mul_assoc,show 2*2 = 4 from rfl]

end FiniteCoupling
