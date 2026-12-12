import NextMoment.Model

/-! Ordinary factors on slots agree with the physical oriented product. -/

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

def occurrences (G : Cover V E I) (A : Finset E) (l : Y → V) (Q : Finset Y) :=
  ((Q ×ˢ Q) ×ˢ A).filter (fun t => l t.1.1 = G.l t.2 ∧ l t.1.2 = G.r t.2)

theorem mem_occurrences :
    ((y,z),e) ∈ G.occurrences A l R₀ ↔
    y ∈ R₀ ∧ z ∈ R₀ ∧ e ∈ A ∧ l y = G.l e ∧ l z = G.r e := by
  simp [occurrences,and_assoc]

def named (F : Cover Y B I) (J : Finset B) (o : B → Option E) (Q : Finset Y) :=
  (F.inside J Q).filter (fun k => (o k).isSome)

def decode (F : Cover Y B I) (o : B → Option E)
    (k : B) (hk : k ∈ F.named J o R₀) :=
  ((F.l k,F.r k),(o k).get (mem_filter.mp hk).2)

theorem decoded {hk : k ∈ F.named J o R₀} : o k = some (F.decode o k hk).2 :=
  (Option.some_get _).symm

theorem Model.decode_mem (h : G.Model A F J l o) (hk : k ∈ F.named J o R₀) :
    F.decode o k hk ∈ G.occurrences A l R₀ := by
  obtain ⟨hj,hl,hr⟩ := mem_inside.mp (mem_filter.mp hk).1
  obtain ⟨he,h₁,h₂,_⟩ := h.ordinary k hj _ (decoded (hk := hk))
  exact mem_occurrences.mpr ⟨hl,hr,he,h₁,h₂⟩

theorem Model.decode_inj (h : G.Model A F J l o) (k) (hk : k ∈ F.named J o R₀)
    (i) (hi : i ∈ F.named J o R₀) (he : F.decode o k hk = F.decode o i hi) : k = i := by
  obtain ⟨_,_,ha,hl,hr⟩ := mem_occurrences.mp (h.decode_mem hi)
  apply (h.ord_complete (F.l i) (F.r i) _ ha hl hr).unique
  · exact ⟨(mem_inside.mp (mem_filter.mp hk).1).1,congrArg (·.1.1) he,congrArg (·.1.2) he,
      (decoded (hk := hk)).trans (congrArg (fun z => some z.2) he)⟩
  · exact ⟨(mem_inside.mp (mem_filter.mp hi).1).1,rfl,rfl,decoded (hk := hi)⟩

theorem Model.decode_surj (h : G.Model A F J l o) (t) (ht : t ∈ G.occurrences A l R₀) :
    ∃ k, ∃ hk : k ∈ F.named J o R₀, F.decode o k hk = t := by
  obtain ⟨⟨y,z⟩,e⟩ := t
  obtain ⟨hy,hz,ha,hl,hr⟩ := mem_occurrences.mp ht
  obtain ⟨k,⟨hj,rfl,rfl,ho⟩,_⟩ := h.ord_complete y z e ha hl hr
  have hk : k ∈ F.named J o R₀ :=
    mem_filter.mpr ⟨mem_inside.mpr ⟨hj,hy,hz⟩,by simp [ho]⟩
  exact ⟨k,hk,Prod.ext rfl (Option.some.inj ((decoded (hk := hk)).symm.trans ho))⟩

variable [DecidableEq I]

theorem Model.prod_named (h : G.Model A F J l o) (w : E → ℝ) (Q : Finset Y) (f : Y → I) :
    (∏ k ∈ F.named J o Q, (1 + F.edge (slotWeights o w) f k)) =
    ∏ y ∈ Q, ∏ z ∈ Q, (G.gas A w).pair (Gas.site l f y) (Gas.site l f z) := by
  let val (t : (Y × Y) × E) :=
    G.pairFactor w (Gas.site l f t.1.1) (Gas.site l f t.1.2) t.2
  calc
    _ = ∏ t ∈ G.occurrences A l Q, val t := by
      refine prod_bij (F.decode o) (fun _ hk => h.decode_mem hk) h.decode_inj h.decode_surj ?_
      intro k hk
      have he := decoded (hk := hk)
      obtain ⟨_,hl,hr,hf⟩ := h.ordinary k (mem_inside.mp (mem_filter.mp hk).1).1 _ he
      simp only [val,Gas.site,pairFactor,show (F.decode o k hk).1 = (F.l k,F.r k) from rfl,
        hl,hr,if_true,and_self,edge,hf,slotWeights,he,Option.elim_some]
    _ = ∏ t ∈ (Q ×ˢ Q) ×ˢ A, val t := by
      apply prod_subset (filter_subset _ _)
      intro t ht hn
      have hh := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
      exact if_neg hh
    _ = _ := by
      rw [prod_product]
      simp_rw [pair_eq]
      exact prod_product Q Q (fun x => ∏ i ∈ A,
        G.pairFactor w (Gas.site l f x.1) (Gas.site l f x.2) i)

end Cover
end
end NextMoment
