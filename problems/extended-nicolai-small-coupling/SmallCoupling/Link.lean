import SmallCoupling.Row
import SmallCoupling.Sector

/-! CAR pairs in the orientation of Fracton.row. Negate each edge when reversing the odd triple. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Fracton (Mode)

def asMode {a : Op V} (ha : ac a a = 0) (hd : ac a (star a) = 1) : Mode V :=
  ⟨a.toLinearMap,(star a).toLinearMap,nil_apply ha,nil_apply (ac_star_zero ha),
    fun v => (add_comm _ _).trans (ac_one hd v)⟩

theorem apart {a b : Op V} {ha : ac a a = 0} {hd : ac a (star a) = 1}
    {hb : ac b b = 0} {he : ac b (star b) = 1}
    (xab : ac b a = 0) (xab' : ac b (star a) = 0) (xba : ac a (star b) = 0) :
    (asMode ha hd).Separate (asMode hb he) :=
  ⟨⟨ac_apply xab,ac_apply xab'⟩,
    ⟨ac_apply ((ac_symm _ _).trans xba),ac_apply (ac_star_zero xab)⟩⟩

def minusMode (m : Mode V) : Mode V :=
  ⟨-m.c,-m.d,by intro v; simp [m.cc],by intro v; simp [m.dd],
    by intro v; simp [m.dc]⟩

omit [CompleteSpace V] in
theorem apart_right {a b : Mode V} (h : a.Separate b) : a.Separate (minusMode b) := by
  constructor <;> constructor <;> intro v <;>
    simp [minusMode,h.c.c v,h.d.c v,h.c.d v,h.d.d v]

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def nodes (i : Fin n) : Mode V :=
  asMode (L.xx (ZMod.finEquiv n i) _) (L.xac _)

def links (i : Fin n) : Mode V :=
  minusMode (asMode (L.hh (ZMod.finEquiv n i) _) (L.hac _))

theorem nodes_apart : Pairwise (fun i j => (L.nodes i).Separate (L.nodes j)) := by
  intro i j h
  have t := (ZMod.finEquiv n).injective.ne h
  exact apart (L.xx _ _) ((L.xd _ _).trans (if_neg t.symm)) ((L.xd _ _).trans (if_neg t))

theorem links_apart : Pairwise (fun i j => (L.links i).Separate (L.links j)) := by
  intro i j h
  have t := (ZMod.finEquiv n).injective.ne h
  apply apart_right
  apply Mode.Separate.symm
  apply apart_right
  exact apart (L.hh _ _) ((L.hd _ _).trans (if_neg t)) ((L.hd _ _).trans (if_neg t.symm))

theorem node_link (i j : Fin n) : (L.nodes i).Separate (L.links j) :=
  apart_right (apart (L.hx _ _) (L.hxd _ _) (L.xhd _ _))

theorem nodes_sum : (∑ i, (L.nodes i).c) = L.U.toLinearMap := by
  apply LinearMap.ext
  intro x
  change _ = (∑ i, L.x i) x
  rw [LinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  exact Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ (fun _ => rfl)

theorem links_step (i : Fin n) :
    (L.links i).c * (L.nodes (i+1)).c * (L.nodes i).c = (L.q (ZMod.finEquiv n i)).toLinearMap := by
  apply LinearMap.ext
  intro x
  change -(L.h (ZMod.finEquiv n i) (L.x (ZMod.finEquiv n (i+1)) (L.x (ZMod.finEquiv n i) x))) =
    L.x _ (L.x _ (L.h _ x))
  rw [map_add,map_one,ac_apply (L.hx _ _),neg_neg,ac_apply (L.hx _ _),map_neg,
    ac_apply (L.xx _ _),neg_neg]

end Chain
end SmallCoupling
