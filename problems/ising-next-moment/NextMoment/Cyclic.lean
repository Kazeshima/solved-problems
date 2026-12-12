import NextMoment.Parity

/-! Splitting any other vertex on a spanning cycle gives at most four choices. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

theorem rest_no_fork (h : G.Failed U L) (ht : ∀ v ∈ U, (G.star L v).card = 2)
    (hu : u ∈ U) (hne : u ≠ G.a) (ho : G.On U D) (hs : L ⊆ D)
    {S T : Finset E} (hS : S ∈ G.options D u) (hT : T ∈ G.options D u)
    (eq : S ∩ L = T ∩ L) : T ⊆ S := by
  obtain ⟨sub,ok⟩ := mem_options.mp hS
  obtain ⟨sub',ok'⟩ := mem_options.mp hT
  intro i hi
  by_contra hn
  obtain ⟨id,iu⟩ := mem_star.mp (sub' hi)
  have he : i ∉ L := by
    intro hl
    have := (show i ∈ T ∩ L from mem_inter.mpr ⟨hi,hl⟩)
    rw [← eq] at this
    exact hn (mem_inter.mp this).1
  have hc : S ∩ L ⊆ G.star L u := fun j hj =>
    mem_star.mpr ⟨(mem_inter.mp hj).2,(mem_star.mp (sub (mem_inter.mp hj).1)).2⟩
  have inj := insert_subset_iff.mpr (show i ∈ D ∧ L ⊆ D from ⟨id,hs⟩)
  have s0 : G.Survives (insert i L) u (S ∩ L) := by
    apply ok.restrict inj
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp [hn]
    simp [hj]
  have s1 : G.Survives (insert i L) u (insert i (S ∩ L)) := by
    rw [eq]
    apply ok'.restrict inj
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp [hi]
    have hn' : j ≠ i := ne_of_mem_of_not_mem hj he
    simp [hj,hn']
  obtain ⟨⟨p,hp⟩,f,z,hf⟩ := fork h hu he iu (ho i id) hc s0 s1
  exact no_branch h ht hu hne _ (hp.wing hc hf h)

theorem Cyclic.rest (hr : G.Cyclic U D) (hm : G.Minimum U)
    (ho : G.On U D) (hu : u ∈ U.erase G.a) :
    G.factor u * (G.options D u).card ≤ 4 := by
  obtain ⟨L,hs,h,hc,ha⟩ := hr
  have ht (v) (hv : v ∈ U) : (G.star L v).card = 2 := by
    by_cases hn : v = G.a
    · subst v
      simp only [adjusted,if_true] at ha
      omega
    simpa [adjusted,hn] using rest_two h hm hc ha (mem_erase.mpr ⟨hn,hv⟩)
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  have le : (G.options D u).card ≤ (G.star L u).powerset.card := by
    apply card_le_card_of_injOn (fun S => S ∩ L)
    · intro S hS
      exact mem_powerset.mpr (fun j hj => mem_star.mpr ⟨(mem_inter.mp hj).2,
        (mem_star.mp ((mem_options.mp hS).1 (mem_inter.mp hj).1)).2⟩)
    intro S hS T hT eq
    exact Subset.antisymm (rest_no_fork h ht hu hne ho hs hT hS eq.symm)
      (rest_no_fork h ht hu hne ho hs hS hT eq)
  rw [card_powerset,ht u hu] at le
  simpa [factor,hne] using le

theorem Cyclic.price (hr : G.Cyclic U D) (hm : G.Minimum U) (h : G.Failed U D)
    (b : V → ℝ) (hb : ∀ v ∈ U, 0 ≤ b v) :
    G.cost b U D ≤
      4 * (∑ v ∈ U, b v) + 4 * b G.a + 2 * b G.a * (G.cycEdges U D).card := by
  let c (v) : ℝ := b v * ((G.factor v : ℝ) * (G.options D v).card)
  have he (v) (hv : v ∈ U.erase G.a) : c v ≤ 4 * b v := by
    have ht : (G.factor v : ℝ) * (G.options D v).card ≤ 4 := by
      exact_mod_cast hr.rest hm h.edges hv
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ht (hb _ (mem_erase.mp hv).2)
  have lt := sum_le_sum he
  rw [← mul_sum] at lt
  obtain ⟨L,hs,hl,hc,ha⟩ := hr
  have le := (extension_cost hl hm h.root h.edges hs).trans
    (Nat.add_le_add (weighted_options_le ..)
      (Nat.mul_le_mul_left _ (card_le_card (root_extras hl hs hc ha))))
  rw [ha] at le
  have lc : (G.factor G.a : ℝ) * (G.options D G.a).card ≤
      2^3 + 2 * (G.cycEdges U D).card := by exact_mod_cast le
  change (∑ v ∈ U, c v) ≤ _
  rw [← sum_erase_add U c h.root,← sum_erase_add U b h.root]
  unfold c at lt ⊢
  linarith only [lt,mul_le_mul_of_nonneg_left lc (hb _ h.root)]

end Cover
end
end NextMoment
