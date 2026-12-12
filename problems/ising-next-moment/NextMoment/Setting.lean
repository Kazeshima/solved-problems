import NextMoment.Stars

/-! Fix the first moment and let the couplings vary in the interior. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

structure Setting (s : Shape) (β : ℝ) where
  t : ℝ
  pos : 0 < t
  lt : t < 1
  beta : 0 < β
  room : β < t^s.kappa

variable {s : Shape} {β : ℝ}
namespace Setting
variable (p : s.Setting β)

def link := β / p.t^s.kappa

theorem link_pos : 0 < p.link := div_pos p.beta (pow_pos p.pos _)
theorem link_lt : p.link < 1 := (div_lt_one (pow_pos p.pos _)).mpr p.room

theorem link_ge : β ≤ p.link :=
  le_div_self p.beta.le (pow_pos p.pos _) (pow_le_one₀ p.pos.le p.lt.le)

def data : Parameters s.Node where
  b i := if i.val < s.d then p.t else if i.val = s.d then p.link else 1-p.t
  pos i := by
    split_ifs
    · exact p.pos
    · exact p.link_pos
    · exact sub_pos.mpr p.lt
  lt i := by
    split_ifs
    · exact p.lt
    · exact p.link_lt
    · exact sub_lt_self _ p.pos

@[simp] theorem near_value : p.data.b s.near = p.link := by simp [data,near]

@[simp] theorem far_value : p.data.b s.far = 1-p.t := by simp [data,far]

theorem prod_core {D : Finset s.Node} (h : D ⊆ s.core) :
    ∏ i ∈ D, p.data.b i = p.t ^ D.card := by
  rw [← prod_const]
  exact prod_congr rfl fun i hi => if_pos (s.core_mem.mp (h hi))

theorem at_root : s.net.vertex p.data univ s.root = β := by
  rw [vertex,s.root_full,prod_insert (fun h => s.near_out (mem_star.mp h).1),
    p.prod_core star_sub,near_value,s.root_count,link]
  exact div_mul_cancel₀ _ (pow_pos p.pos _).ne'

theorem mean : s.net.q p.data univ 1 = (1-β) / 2 := by
  rw [q_one]
  change (1-s.net.vertex _ _ s.root)/2 = _
  rw [p.at_root]

theorem at_near : s.net.vertex p.data univ s.near = p.link * (1-p.t) := by
  rw [vertex,s.near_full,prod_pair (by simp [near,far,Fin.ext_iff]),near_value,far_value]

theorem other {v : s.Node} (hv : v ∈ s.core.erase s.root) :
    s.net.vertex p.data univ v = p.t ^ (s.net.star s.core v).card := by
  rw [vertex,s.other_star hv,p.prod_core star_sub]

theorem small_edge :
    s.net.vertex p.data univ s.near * p.data.tau s.near ≤ (1-p.t) / β := by
  rw [at_near,Parameters.tau,near_value]
  have ht := p.link_pos
  have hb := p.beta
  have hw := sub_pos.mpr p.lt
  have he : p.link * (1-p.t) * ((1-p.link^2) / p.link^2) =
      (1-p.t)/p.link - (1-p.t)*p.link := by
    field_simp
    ring
  rw [he]
  exact le_trans (sub_le_self _ (mul_pos hw ht).le) (div_le_div_of_nonneg_left hw.le hb p.link_ge)

end Setting

end Shape
end
end NextMoment
