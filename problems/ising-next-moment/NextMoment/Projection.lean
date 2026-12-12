import NextMoment.Collisions

/-! Projecting a failed slot cluster produces a failed cluster on the set of occupied labels. -/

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

def projected (A : Finset E) (o : B → Option E) (H : Finset B) :=
  A.filter (fun e => ∃ k ∈ H, o k = some e)

theorem mem_projected : e ∈ projected A o H ↔ e ∈ A ∧ ∃ k ∈ H, o k = some e :=
  mem_filter

theorem Model.project_edge (h : G.Model A F J l o) (hs : H ⊆ J) (hk : k ∈ H)
    (he : o k = some e) : e ∈ projected A o H :=
  mem_projected.mpr ⟨(h.ordinary k (hs hk) e he).1,k,hk,he⟩

theorem Model.on_image (h : G.Model A F J l o) (hs : H ⊆ J) (ho : F.On R₀ H) :
    G.On (R₀.image l) (projected A o H) := by
  intro e he
  obtain ⟨_,i,hi,ho'⟩ := mem_projected.mp he
  obtain ⟨_,h₁,h₂,_⟩ := h.ordinary i (hs hi) _ ho'
  exact ⟨mem_image.mpr ⟨_,(ho i hi).1,h₁⟩,mem_image.mpr ⟨_,(ho i hi).2,h₂⟩⟩

theorem Model.conn_image (h : G.Model A F J l o) (hs : H ⊆ J) (hc : F.Conn R₀ H) :
    G.Conn (R₀.image l) (projected A o H) := by
  intro p hp v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have he : ∀ k ∈ H, p (l (F.l k)) ↔ p (l (F.r k)) := by
    intro k hk
    cases e : o k with
    | none => rw [(h.hard k (hs hk) e).1]
    | some j =>
      obtain ⟨_,h₁,h₂,_⟩ := h.ordinary k (hs hk) j e
      rw [h₁,h₂,hp j (h.project_edge hs hk e)]
  simpa only [Function.comp_apply,h.mark] using hc (p ∘ l) he i hi

theorem Model.pull_section (h : G.Model A F J l o) (hs : H ⊆ J) {f : V → I}
    (hf : G.Section (projected A o H) f) : F.Section H (f ∘ l) := by
  refine ⟨by simp [h.mark,h.sheet,hf.1],fun k hk => ?_⟩
  cases e : o k with
  | none =>
    obtain ⟨h₁,h₂⟩ := h.hard k (hs hk) e
    simp [h₁,h₂]
  | some j =>
    obtain ⟨_,h₁,h₂,h₃⟩ := h.ordinary k (hs hk) j e
    simp only [Function.comp_apply,h₁,h₂,h₃,hf.2 _ (h.project_edge hs hk e)]

theorem Model.failed (h : G.Model A F J l o) (hs : H ⊆ J) (hd : F.Failed R₀ H) :
    G.Failed (R₀.image l) (projected A o H) := by
  exact ⟨mem_image.mpr ⟨_,hd.root,h.mark⟩,h.on_image hs hd.edges,h.conn_image hs hd.conn,
    fun f hf => hd.clash _ (h.pull_section hs hf)⟩

variable [Fintype I] [Fintype V] [Fintype Y] [DecidableEq I]

theorem Model.jet_zero (h : G.Model A F J l o) (P : Parameters E)
    {d : ℕ} (ha : F.a ∉ R₀) (ht : R₀.card ≤ d)
    (hn : ∀ D, ¬ G.Failed (insert G.a (R₀.image l)) D) :
    jet l (G.response A P d) R₀ = 0 := by
  rw [h.response P ha ht]
  apply defect_eq_zero
  intro H hs hd
  apply hn (projected A o H)
  simpa only [image_insert,h.mark] using h.failed hs hd

end Cover
end
end NextMoment
