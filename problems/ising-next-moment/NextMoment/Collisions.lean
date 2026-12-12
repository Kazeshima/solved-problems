import NextMoment.Occurrences

/-! The unnamed factors enforce the hard-core rule for repeated occurrences. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {Y B : Type*} [DecidableEq Y] [DecidableEq B] {F : Cover Y B I}
  {l : Y → V} {o : B → Option E} {J H : Finset B} {y z : Y} {k : B} {R₀ : Finset Y}

variable [DecidableEq I] {f : Y → I}

theorem Model.collide (h : G.Model A F J l o) (w : E → ℝ)
    (hy : y ∈ R₀) (hz : z ∈ R₀) (hne : y ≠ z) (hc : Gas.site l f y = Gas.site l f z) :
    (∏ k ∈ F.inside J R₀, (1 + F.edge (slotWeights o w) f k)) = 0 := by
  obtain ⟨hl,hf⟩ := Prod.mk.inj hc
  obtain ⟨k,hk,ho,he⟩ := h.hard_complete y z hne hl
  have hh : k ∈ F.inside J R₀ ∧ f (F.r k) = f (F.l k) := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem_inside.mpr ⟨hk,hy,hz⟩,hf.symm⟩
    · exact ⟨mem_inside.mpr ⟨hk,hz,hy⟩,hf⟩
  apply prod_eq_zero hh.1
  simp [edge,(h.hard k hk ho).2,hh.2,slotWeights,ho]

theorem Model.no_collisions (h : G.Model A F J l o) (w : E → ℝ)
    (hc : Set.InjOn (Gas.site l f) ↑R₀) :
    (∏ k ∈ F.inside J R₀, (1 + F.edge (slotWeights o w) f k)) =
    ∏ k ∈ F.named J o R₀, (1 + F.edge (slotWeights o w) f k) := by
  symm
  apply prod_filter_of_ne
  intro k hk he
  apply Option.ne_none_iff_isSome.mp
  intro ho
  obtain ⟨hj,hl,hr⟩ := mem_inside.mp hk
  obtain ⟨h₁,h₂⟩ := h.hard k hj ho
  have hn : f (F.r k) ≠ f (F.l k) :=
    fun e => F.loopless k (hc hl hr (Prod.ext h₁ e.symm))
  exact he (by simp [edge,h₂,hn])

theorem Model.represents (h : G.Model A F J l o) (w : E → ℝ) (b : V → ℝ) (Q : Finset Y) :
    F.Represents J l (slotWeights o w) (G.gas A w) G.a b Q := by
  refine ⟨h.mark,fun R _ f => ?_⟩
  unfold Gas.activity Gas.weight boltz
  have he : b ∘ Prod.fst ∘ Gas.site l f = b ∘ l := rfl
  change (∏ y ∈ R, (b ∘ Prod.fst ∘ Gas.site l f) y) * _ = _
  rw [he]
  congr 1
  by_cases hc : Set.InjOn (Gas.site l f) ↑R
  · rw [h.no_collisions w hc,h.prod_named]
    apply prod_congr rfl
    intro i hi
    apply prod_congr rfl
    intro j hj
    exact if_neg (fun e => e.1 (hc hi hj e.2))
  · unfold Set.InjOn at hc
    push_neg at hc
    obtain ⟨y,hy,z,hz,he,hne⟩ := hc
    rw [h.collide w hy hz hne he]
    exact prod_eq_zero hy (prod_eq_zero hz (if_pos ⟨hne,he⟩))

variable [Fintype I] [Fintype V] [Fintype Y]

def response (G : Cover V E I) (A : Finset E) (P : Parameters E) (d : ℕ) :=
  ratio (G.gas A P.tau) (G.base.gas A P.tau) G.a G.x (G.vertex P A) d

theorem Model.response (h : G.Model A F J l o) (P : Parameters E)
    {d : ℕ} (ha : F.a ∉ R₀) (ht : R₀.card ≤ d) :
    jet l (G.response A P d) R₀ =
      F.defect J (G.vertex P A ∘ l) (slotWeights o P.tau) (insert F.a R₀) := by
  unfold Cover.response
  rw [← h.sheet]
  exact ratio_jet (h.represents ..) (h.base.represents ..) ha ht

end Cover
end
end NextMoment
