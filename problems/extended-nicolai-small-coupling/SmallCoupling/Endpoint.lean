import SmallCoupling.Closure
import SmallCoupling.Scalar
import Fracton.Endpoint

/-! Weighted endpoint data. Adding one vertex and its joining edge. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def data (G a b : End ℂ V) : Data :=
  ⟨trace ℂ V G, chi G (LinearMap.range b),
    chi G (LinearMap.ker a ⊓ LinearMap.ker b),
    chi G (LinearMap.range a ⊓ LinearMap.range b),
    chi G (LinearMap.range (a.comp b))⟩

def triple (z : ℂ) (G : End ℂ V) (F : End ℂ W) := (z • G).prodMap ((-G).prodMap F)

theorem Keeps.smul {G : End ℂ V} {s : Submodule ℂ V} (h : Keeps G s) (z : ℂ) :
    Keeps (z • G) s := fun x hx => s.smul_mem z (h x hx)

theorem Keeps.neg {G : End ℂ V} {s : Submodule ℂ V} (h : Keeps G s) :
    Keeps (-G) s := fun x hx => s.neg_mem (h x hx)

theorem Keeps.prod {G : End ℂ V} {F : End ℂ W} {s : Submodule ℂ V} {r : Submodule ℂ W}
    (h : Keeps G s) (k : Keeps F r) : Keeps (G.prodMap F) (s.prod r) :=
  fun _ hx => ⟨h _ hx.1,k _ hx.2⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {G a b : End ℂ V} {F c : End ℂ W} {z : ℂ}
  {i : V →ₗ[ℂ] W} {p : W →ₗ[ℂ] V} {l r : End ℂ (V × V × W)}

theorem triple_chi {s t : Submodule ℂ V} {u : Submodule ℂ W}
    (hs : Keeps G s) (ht : Keeps G t) (hu : Keeps F u) :
    chi (triple z G F) (s.prod (t.prod u)) = z*chi G s - chi G t + chi F u := by
  rw [triple,chi_prod (hs.smul z) (ht.neg.prod hu),chi_prod ht.neg hu,chi_smul,chi_neg]
  ring

theorem triple_trace (z : ℂ) (G : End ℂ V) (F : End ℂ W) :
    trace ℂ _ (triple z G F) = (z-1)*trace ℂ V G + trace ℂ W F := by
  rw [triple,trace_prodMap',trace_prodMap',map_smul,map_neg,smul_eq_mul]
  ring

theorem odd_ker {a : End ℂ V} (x : Homog G G a (-1)) :
    chi G (LinearMap.ker a) = trace ℂ V G + chi G (LinearMap.range a) := by
  rw [x.chi_range (by norm_num)]
  ring

theorem odd_inter {a : End ℂ V} (x : Homog G G a (-1)) {s : Submodule ℂ V} (hs : Keeps G s) :
    chi G (s ⊓ LinearMap.ker a) = chi G s + chi G (s.map a) := by
  rw [x.chi_map (by norm_num) hs]
  ring

theorem weighted_step (d : Extension a b c i p l r)
    (ga : Homog G G a (-1)) (gb : Homog G G b (-1))
    (gc : Homog F F c (-1)) (gi : Homog G F i (-z)) (gp : Homog F G p 1)
    (gl : Homog (triple z G F) (triple z G F) l (-1))
    (gr : Homog (triple z G F) (triple z G F) r (-1))
    (hz : z ≠ 0)
    (hr : chi G (LinearMap.range a) = chi G (LinearMap.range b))
    (hl : chi (triple z G F) (LinearMap.range l) =
      chi (triple z G F) (LinearMap.range r)) :
    data (triple z G F) l r = Data.next z (data G a b) := by
  have ka := ga.ker (by norm_num)
  have kb := gb.ker (by norm_num)
  have kc := gc.ker (by norm_num)
  have hi := gi.chi_range (neg_ne_zero.mpr hz)
  rw [d.exact_left] at hi
  have wh : trace ℂ W F =
      chi G (LinearMap.ker b) + chi F (LinearMap.range i) := by
    have e := gp.chi_range one_ne_zero
    rw [d.exact_middle,d.exact_right,one_mul] at e
    exact (sub_eq_iff_eq_add.mp e.symm)
  have rr : chi (triple z G F) (LinearMap.range r) =
      -chi G (LinearMap.ker b) + chi F (LinearMap.range i) := by
    rw [d.right_image,triple_chi (Keeps.bot _) kb gi.range,chi_bot]
    ring
  have rc : chi F (LinearMap.range c) =
      chi (triple z G F) (LinearMap.range r) - (z-1)*chi G (LinearMap.range b) := by
    rw [← hl,d.left_image,triple_chi ga.range ga.range gc.range,hr]
    ring
  have e : chi F (LinearMap.range i ⊓ LinearMap.ker c) =
      chi F (LinearMap.range i) - z*(chi G (LinearMap.range b) -
        chi G (LinearMap.range a ⊓ LinearMap.range b)) := by
    rw [odd_inter gc gi.range,d.natural_left,gi.chi_map (neg_ne_zero.mpr hz) ga.range,
      d.exact_left,hr]
    ring
  have t : chi F (LinearMap.range c ⊓ LinearMap.range i) =
      chi F (LinearMap.range c) + chi G (LinearMap.ker b) -
        chi G (LinearMap.ker a ⊓ LinearMap.ker b) := by
    have hn := gp.chi_map one_ne_zero gc.range
    rw [d.natural_right,d.exact_middle,ga.chi_map (by norm_num) kb,
      inf_comm (LinearMap.ker b)] at hn
    linear_combination hn
  have lk : chi (triple z G F) (LinearMap.ker l ⊓ LinearMap.ker r) =
      z * chi G (LinearMap.range b ⊓ LinearMap.ker a) - chi G (LinearMap.ker a) +
        chi F (LinearMap.range i ⊓ LinearMap.ker c) := by
    rw [d.left_kernel,d.right_kernel,prod_inf_prod,prod_inf_prod,inf_top_eq,
      inf_comm (LinearMap.ker a),inf_comm (LinearMap.ker c)]
    exact triple_chi (gb.range.inf ka) ka (gi.range.inf kc)
  have li : chi (triple z G F) (LinearMap.range l ⊓ LinearMap.range r) =
      -chi G (LinearMap.range a ⊓ LinearMap.ker b) +
        chi F (LinearMap.range c ⊓ LinearMap.range i) := by
    rw [d.left_image,d.right_image,prod_inf_prod,prod_inf_prod,inf_bot_eq,
      triple_chi (Keeps.bot _) (ga.range.inf kb) (gc.range.inf gi.range),chi_bot]
    ring
  have hrl : chi (triple z G F) (LinearMap.range r ⊓ LinearMap.ker l) =
      -chi G (LinearMap.ker a ⊓ LinearMap.ker b) +
        chi F (LinearMap.range i ⊓ LinearMap.ker c) := by
    rw [d.right_image,d.left_kernel,prod_inf_prod,prod_inf_prod,bot_inf_eq,
      inf_comm (LinearMap.ker b),triple_chi (Keeps.bot _) (ka.inf kb) (gi.range.inf kc),chi_bot]
    ring
  simp only [data,Data.next,LinearMap.range_comp]
  congr 1
  · rw [triple_trace,wh,hi,odd_ker gb]
    ring
  · rw [rr,hi,odd_ker gb]
    ring
  · rw [lk,e,hi,odd_ker ga,odd_inter ga gb.range,hr]
    ring
  · rw [li,t,rc,rr,odd_inter gb ga.range,d.anticommutation,hr,hi,odd_ker gb]
    ring
  · rw [gl.chi_map (by norm_num) gr.range,hrl,rr,e,hi,odd_ker gb]
    ring

end SmallCoupling.Graded
