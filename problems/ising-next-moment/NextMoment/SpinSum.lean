import NextMoment.Bonds

/-! Agreement with the Ising partition normalized by the all-equal spin weight. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

variable (G : Cover V E I) (A : Finset E) (sites : Finset (V × I))

def cutWeight := ∏ e ∈ A, ∏ i : I, G.toll P sites e i

theorem weight_cut :
    (G.gas A P.tau).weight (G.vertex P A ∘ Prod.fst) sites = G.cutWeight P A sites := by
  have he (p : V × I) : (G.vertex P A ∘ Prod.fst) p =
      ∏ e ∈ A, if G.Touch p.1 e then P.b e else 1 := by
    rw [Function.comp_apply,vertex,star,prod_filter]
  rw [Gas.weight]
  simp_rw [he,pair_eq]
  have hp (p : V × I) :
      (∏ q ∈ sites, ∏ e ∈ A, G.pairFactor P.tau p q e) =
      ∏ e ∈ A, ∏ q ∈ sites, G.pairFactor P.tau p q e := prod_comm
  simp_rw [hp]
  rw [prod_comm,prod_comm (s := sites) (t := A),← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  rw [G.prod_vertices P sites e,G.prod_pairs P sites e,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => G.toll_eq P sites e i)

def term : Series := C ℝ (G.cutWeight P A sites) * X^sites.card

def sumOn (allowed : Finset (V × I)) := ∑ S ∈ allowed.powerset, G.term P A S

theorem sumOn_eq (allowed : Finset (V × I)) :
    uniform V ((G.gas A P.tau).part (G.vertex P A ∘ Prod.fst) Prod.fst allowed) =
      G.sumOn P A allowed := by
  rw [Gas.part,map_sum]
  apply sum_congr rfl
  intro S _
  rw [G.weight_cut P A S,map_mul,map_prod,term]
  simp [uniform,prod_const]

theorem partition_eq :
    partition (G.gas A P.tau) (G.vertex P A) = G.sumOn P A univ :=
  G.sumOn_eq P A univ

def downSum :=
  ∑ S ∈ (univ : Finset (V × I)).powerset, if (G.a,G.x) ∈ S then G.term P A S else 0

theorem downSum_eq :
    G.downSum P A = G.sumOn P A univ - G.sumOn P A (univ.erase (G.a,G.x)) := by
  let T : Finset (V × I) := univ
  let p := (G.a,G.x)
  have he : T.powerset.filter (fun S => p ∉ S) = (T.erase p).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · exact fun h i hi => mem_erase.mpr ⟨fun e => h.2 (e ▸ hi),h.1 hi⟩
    · exact fun h => ⟨h.trans (erase_subset ..),fun hp => not_mem_erase p T (h hp)⟩
  have hh := sum_filter_add_sum_filter_not T.powerset (fun S => p ∈ S) (G.term P A)
  rw [he,sum_filter] at hh
  exact eq_sub_of_add_eq hh

end Cover
end
end NextMoment
