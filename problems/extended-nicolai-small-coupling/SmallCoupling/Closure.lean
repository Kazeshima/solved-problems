import SmallCoupling.ClassTrace
import Mathlib.Tactic.LinearCombination

/-! The signed closing-edge formula. The kernel and image identities refine Fracton.rank_cone. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {q t G : End ℂ V} {z : ℂ}

def twin (z : ℂ) (G : End ℂ V) := G.prodMap (z • G)

omit [FiniteDimensional ℂ V] in
theorem weighted_cone (hq : Homog G G q z) (ht : Homog G G t 1) :
    Homog (twin z G) (twin z G) (cone q t) z := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> simp [twin,hq _,ht _,smul_sub]

theorem cone_range (hq : Homog G G q z) (ht : Homog G G t 1) (hz : z ≠ 0) :
    chi (twin z G) (LinearMap.range (cone q t)) = chi G (LinearMap.range q) +
      z * chi G ((LinearMap.ker q).map t ⊔ LinearMap.range q) := by
  let A := LinearMap.range (cone q t)
  let p := LinearMap.fst ℂ V V
  let j := LinearMap.inr ℂ V V
  let S := (LinearMap.ker q).map t ⊔ LinearMap.range q
  have hp : A.map p = LinearMap.range q := by
    ext x
    constructor
    · rintro ⟨y,⟨w,rfl⟩,rfl⟩
      exact ⟨w.1,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨(w,0),rfl⟩,rfl⟩
  have hj : A ⊓ LinearMap.ker p = S.map j := by
    ext x
    constructor
    · rintro ⟨⟨⟨u,w⟩,rfl⟩,he⟩
      change q u = 0 at he
      refine ⟨t u - q w, Submodule.mem_sup.mpr ?_,?_⟩
      · exact ⟨_,⟨u,mem_ker.mpr he,rfl⟩,_,⟨-w,map_neg q w⟩,(sub_eq_add_neg _ _).symm⟩
      · simp [j,he]
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,⟨u,hu,rfl⟩,b,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨⟨(u,-w),?_⟩,rfl⟩
      simp [j,mem_ker.mp hu]
  have sp : Homog (twin z G) G p 1 := fun _ => (one_smul ℂ _).symm
  have sj : Homog G (twin z G) j z := by intro x; simp [twin,j]
  have d : Keeps G S := (ht.image (hq.ker hz)).sup hq.range
  have r := sp.chi_map one_ne_zero (show Keeps (twin z G) A from (weighted_cone hq ht).range)
  rw [hp,hj,sj.chi_map hz d,ker_eq_bot.mpr LinearMap.inr_injective,
    inf_bot_eq,chi_bot,sub_zero,one_mul] at r
  exact eq_add_of_sub_eq r.symm

theorem close_trace (hq : Homog G G q z) (ht : Homog G G t 1) (hz : z ≠ 0) :
    homTrace (cone q t) (twin z G) =
      (1+z)*(homTrace q G -
        (chi G ((LinearMap.ker q).map t ⊔ LinearMap.range q) - chi G (LinearMap.range q))) := by
  have a := (weighted_cone hq ht).chi_range hz
  have b := hq.chi_range hz
  have d : trace ℂ (V × V) (twin z G) = trace ℂ V G + z*trace ℂ V G := by
    rw [twin,trace_prodMap',map_smul,smul_eq_mul]
  rw [cone_range hq ht hz,d] at a
  rw [homTrace,homTrace,cone_range hq ht hz]
  apply mul_left_cancel₀ hz
  linear_combination a - (z+1)*b

end SmallCoupling.Graded
