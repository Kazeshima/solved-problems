import NextMoment.Indices

/-! The first two possible multiplicity profiles on a rooted support. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {m : V →₀ ℕ} {a u v : V} {U T : Finset V}

def footprint (a : V) (m : V →₀ ℕ) := insert a m.support
def key (a : V) (U : Finset V) := index id (U.erase a)
def repeated (a : V) (U : Finset V) (u : V) := key a U + Finsupp.single u 1

@[simp] theorem key_footprint (ha : a ∈ U) : footprint a (key a U) = U := by
  rw [footprint,key,plain_support,insert_erase ha]

@[simp] theorem repeated_footprint (ha : a ∈ U) (hu : u ∈ U) :
    footprint a (repeated a U u) = U := by
  rw [footprint,repeated,supp_one,insert_comm,← footprint,key_footprint ha,insert_eq_of_mem hu]

theorem key_degree (ha : a ∈ U) : (key a U).degree + 1 = U.card := by
  rw [key,index_degree,card_erase_add_one ha]

theorem repeated_degree (ha : a ∈ U) : (repeated a U u).degree = U.card := by
  rw [repeated,Finsupp.degree_add,Finsupp.degree_single,key_degree ha]

theorem key_sub (a : V) (m : V →₀ ℕ) : key a (footprint a m) ≤ m := by
  rw [Finsupp.le_def]
  intro i
  rw [key,plain_value]
  split
  next hi =>
    have h := mem_erase.mp hi
    have hh := Finsupp.mem_support_iff.mp ((mem_insert.mp h.2).resolve_left h.1)
    exact Nat.one_le_iff_ne_zero.mpr hh
  · exact Nat.zero_le _

theorem degree_one (h : m.degree = 1) : ∃ u, m = Finsupp.single u 1 := by
  have hn : m ≠ 0 := by intro e; rw [e,Finsupp.degree_zero] at h; contradiction
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have he := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
  have he' := congrArg Finsupp.degree he
  rw [Finsupp.degree_add,Finsupp.degree_single,h] at he'
  have hz : (m - Finsupp.single i 1).degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff _).mp hz,zero_add] at he
  exact ⟨i,he.symm⟩

theorem footprint_bound (a : V) (m : V →₀ ℕ) :
    (footprint a m).card ≤ m.degree + 1 := by
  have he := congrArg Finsupp.degree (tsub_add_cancel_of_le (key_sub a m))
  rw [Finsupp.degree_add] at he
  rw [← key_degree (show a ∈ footprint a m from mem_insert_self ..)]
  omega

theorem footprint_eq_key (h : (footprint a m).card = m.degree + 1) :
    m = key a (footprint a m) := by
  have he := tsub_add_cancel_of_le (key_sub a m)
  have he' := congrArg Finsupp.degree he
  rw [Finsupp.degree_add] at he'
  have hk := key_degree (show a ∈ footprint a m from mem_insert_self ..)
  have hz : (m - key a (footprint a m)).degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff _).mp hz,zero_add] at he
  exact he.symm

theorem footprint_eq_repeated (h : (footprint a m).card = m.degree) :
    ∃ u ∈ footprint a m, m = repeated a (footprint a m) u := by
  have he := tsub_add_cancel_of_le (key_sub a m)
  have he' := congrArg Finsupp.degree he
  rw [Finsupp.degree_add] at he'
  have hk := key_degree (show a ∈ footprint a m from mem_insert_self ..)
  obtain ⟨u,hu⟩ := degree_one (show (m - key a (footprint a m)).degree = 1 by omega)
  rw [hu,add_comm] at he
  have hh : u ∈ m.support := by
    rw [← he,supp_one]
    exact mem_insert_self ..
  exact ⟨u,mem_insert_of_mem hh,he.symm⟩

theorem repeated_inj (ha : a ∈ U) (hu : u ∈ U) {T : Finset V}
    (ht : a ∈ T) (hv : v ∈ T) (he : repeated a U u = repeated a T v) :
    U = T ∧ u = v := by
  have hs := congrArg (footprint a) he
  rw [repeated_footprint ha hu,repeated_footprint ht hv] at hs
  subst T
  have h := congrArg (fun m : V →₀ ℕ => m u) (add_left_cancel
    (show key a U + Finsupp.single u 1 = key a U + Finsupp.single v 1 from he))
  by_cases e : u = v
  · exact ⟨rfl,e⟩
  · simp [Finsupp.single_apply,Ne.symm e] at h

end
end NextMoment
