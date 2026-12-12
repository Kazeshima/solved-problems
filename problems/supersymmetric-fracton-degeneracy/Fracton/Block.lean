import Fracton.Homotopy
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A block with a distinguished annihilator. The proof uses no simultaneous
diagonalization of the remaining operators. -/

noncomputable section
namespace Fracton.Block
open Module LinearMap Submodule

abbrev Duo (V : Type) := WithLp 2 (V × V)
abbrev Quad (V : Type) := Duo (Duo V)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def pair (x y : V) : Duo V := (WithLp.linearEquiv 2 ℂ (V × V)).symm (x,y)

@[simp] theorem pair_fst (x y : V) : (pair x y).fst = x := rfl
@[simp] theorem pair_snd (x y : V) : (pair x y).snd = y := rfl
@[simp] theorem pair_eta (x : Duo V) : pair x.fst x.snd = x := rfl

theorem duo_ext {x y : Duo V} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  (WithLp.linearEquiv 2 ℂ (V × V)).injective (Prod.ext h k)

def quad (x y z w : V) : Quad V := pair (pair x y) (pair z w)

theorem quad_ext {x y : Quad V} (h : x.fst.fst = y.fst.fst) (k : x.fst.snd = y.fst.snd)
    (l : x.snd.fst = y.snd.fst) (r : x.snd.snd = y.snd.snd) : x = y :=
  duo_ext (duo_ext h k) (duo_ext l r)

def embed : V →ₗ[ℂ] Duo V where
  toFun := fun x => pair x 0
  map_add' := by intro x y; apply duo_ext <;> simp
  map_smul' := by intro c x; apply duo_ext <;> simp

@[simp] theorem embed_apply (x : V) : embed x = pair x 0 := rfl

theorem embed_injective : Function.Injective (embed : V →ₗ[ℂ] Duo V) :=
  fun _ _ h => congrArg (fun z : Duo V => z.fst) h

def differential (T J : Op V) : Op (Duo V) where
  toFun := fun x => pair (J x.fst + T x.snd) (-J x.snd)
  map_add' := by intro x y; apply duo_ext <;> simp [neg_add,add_assoc,add_comm,add_left_comm]
  map_smul' := by intro c x; apply duo_ext <;> simp [smul_add]

@[simp] theorem differential_fst (T J : Op V) (x : Duo V) :
    (differential T J x).fst = J x.fst + T x.snd := rfl

@[simp] theorem differential_snd (T J : Op V) (x : Duo V) :
    (differential T J x).snd = -J x.snd := rfl

def contraction (U : Op V) : Op (Duo V) where
  toFun := fun x => pair 0 (U x.fst)
  map_add' := by intro x y; apply duo_ext <;> simp
  map_smul' := by intro c x; apply duo_ext <;> simp

@[simp] theorem contraction_apply (U : Op V) (x : Duo V) :
    contraction U x = pair 0 (U x.fst) := rfl

variable {T J : Op V} {d : ℝ}

structure Data (T J : Op V) (d : ℝ) : Prop where
  nil : ∀ x, J (J x) = 0
  commute : ∀ x, J (T x) = T (J x)
  positive : 0 < d
  bound : ∀ x, d * ‖x‖^2 ≤ ‖T x‖^2

namespace Data
variable (h : Data T J d)
include h

theorem injective : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  by_contra hn
  have he : x ≠ 0 := hn
  have ha := h.bound x
  rw [mem_ker.mp hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ha
  exact not_le_of_gt (mul_pos h.positive (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he))) ha

theorem homotopy {U : Op V} (right : ∀ x, T (U x) = x) :
    Homotopy (differential T J) (contraction U) d := by
  have left (x : V) : U (T x) = x := h.injective (right _)
  have hc (x : V) : J (U x) = U (J x) := by
    apply h.injective
    rw [← h.commute,right,right]
  constructor
  · intro x
    apply duo_ext <;> simp [h.nil,h.commute]
  · intro x
    apply duo_ext <;> simp [right,left,hc,add_assoc]
  · exact h.positive.le
  · intro x
    have e := h.bound (U x.fst)
    rw [right] at e
    simp [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.snd‖]

end Data

variable [FiniteDimensional ℂ V]

theorem adjoint_embed (T J : Op V) (x : V) :
    adjoint (differential T J) (embed x) = pair (adjoint J x) (adjoint T x) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp [adjoint_inner_right,inner_add_left]

def core (T J : Op V) (d : ℝ) :=
  (ker J ⊓ ker (adjoint J)) ⊓ ker (T.comp (adjoint T) - (d:ℂ) • LinearMap.id)

theorem mem_core {x : V} : x ∈ core T J d ↔
    (J x = 0 ∧ adjoint J x = 0) ∧ T (adjoint T x) = (d:ℂ) • x := by
  simp [core,mem_ker,sub_eq_zero]

namespace Data
variable (h : Data T J d)
include h

private theorem right_inverse : ∃ U : Op V, ∀ x, T (U x) = x := by
  obtain ⟨U,hu⟩ := T.exists_rightInverse_of_surjective
    (range_eq_top.mpr (LinearMap.surjective_of_injective h.injective))
  exact ⟨U,fun x => DFunLike.congr_fun hu x⟩

theorem lower {E : ℝ} {x : Duo V} (hx : x ∈ level (differential T J) E) (hn : x ≠ 0) :
    d ≤ E := by
  obtain ⟨_,hu⟩ := h.right_inverse
  exact (h.homotopy hu).lower hx hn

theorem ground_space : level (differential T J) d ⊓ ker (differential T J) =
    (core T J d).map embed := by
  obtain ⟨U,hu⟩ := h.right_inverse
  have hs := h.homotopy hu
  ext x
  constructor
  · rintro ⟨hx,hk⟩
    have e := hs.sharp hx hk
    have ht := h.bound (U x.fst)
    rw [hu] at ht
    simp [WithLp.prod_norm_sq_eq_of_L2] at e
    have hz : x.snd = 0 := norm_eq_zero.mp (by nlinarith)
    have he : embed x.fst = x := duo_ext rfl hz.symm
    refine ⟨x.fst,?_,he⟩
    have hy := (hs.saturation hk).mp hx
    rw [← he,adjoint_embed] at hy
    have h₁ : J x.fst = 0 := by
      have hh := congrArg (fun z : Duo V => z.fst) (mem_ker.mp hk)
      simpa [hz] using hh
    have h₂ : adjoint J x.fst = 0 := by
      simpa using congrArg (fun z : Duo V => z.fst) hy
    have h₃ : adjoint T x.fst = (d:ℂ) • U x.fst := by
      simpa using congrArg (fun z : Duo V => z.snd) hy
    apply mem_core.mpr
    rw [h₃,map_smul,hu]
    exact ⟨⟨h₁,h₂⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_core.mp hy
    have hk : differential T J (embed y) = 0 := by apply duo_ext <;> simp [h₁]
    refine ⟨(hs.saturation hk).mpr ?_,hk⟩
    rw [adjoint_embed]
    apply duo_ext
    · simp [h₂]
    · apply h.injective
      simp [h₃,hu]

theorem multiplicity : dim (level (differential T J) d) = 2 * dim (core T J d) := by
  obtain ⟨_,hu⟩ := h.right_inverse
  rw [doublets (h.homotopy hu).nil h.positive.ne',h.ground_space,dim_map_inj _ _ embed_injective]

end Data
end Fracton.Block
