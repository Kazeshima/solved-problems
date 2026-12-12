import PoweredCatalan.Views

/-! A common indexing scheme for the two splittings. -/

namespace PoweredCatalan
open Finset

abbrev Joint (A : Type) := (_i : Word × Word) × (A × A)

def pieces {A : Type} (a : Word) (L R : Word → Finset A) (d : A → ℕ) :
    Finset (Joint A) :=
  (splits a).sigma fun i => ((L i.1) ×ˢ (R i.2)).filter (fun z => high i.2 < d z.1)

theorem mem_pieces {A : Type} {a p r : Word} {L R : Word → Finset A} {d : A → ℕ} {u v : A} :
    (⟨(p,r),(u,v)⟩ : Joint A) ∈ pieces a L R d ↔
      Shard p r a ∧ u ∈ L p ∧ v ∈ R r ∧ high r < d u := by
  simp only [pieces,mem_sigma,mem_splits,mem_filter,mem_product,and_assoc]

theorem sum_pieces {A : Type} (a : Word) (L R : Word → Finset A)
    (d : A → ℕ) (g : Word → A → A → ℤ) :
    ∑ i ∈ pieces a L R d, g i.1.2 i.2.1 i.2.2 =
      ∑ i ∈ splits a, ∑ u ∈ L i.1, ∑ v ∈ R i.2,
        if high i.2 < d u then g i.2 u v else 0 := by
  simp only [pieces,sum_sigma,sum_filter,sum_product]

abbrev layout (M : ℕ) (a : Word) := pieces a closed (paths 0) (stop M)

def pack (a : Word) (i : Joint Trace) := assemble a i.2.1 i.2.2

variable {M x : ℕ} {p r a : Word} {t s : Trace}

theorem layout_ok (ha : Alphabet M a)
    (hi : (⟨(p,r),(t,s)⟩ : Joint Trace) ∈ layout M a) :
    Weave t s (assemble a t s) ∧ labels (assemble a t s) = a ∧ width 1 t = 1 ∧
    labels t = p ∧ labels s = r := by
  obtain ⟨h,ht,hs,hb⟩ := mem_pieces.mp hi
  obtain ⟨lt,vt,kt⟩ := mem_closed.mp ht
  obtain ⟨ls,vs⟩ := mem_paths.mp hs
  obtain ⟨hw,he⟩ := h.assemble_ok ha lt ls vt vs
    (fun i h => lt_of_le_of_lt (le_high h) hb)
  exact ⟨hw,he,kt,lt,ls⟩

theorem pack_ok (ha : Alphabet M a) (i : Joint Trace) (hi : i ∈ layout M a) :
    pack a i ∈ paths 1 a := by
  rcases i with ⟨⟨p,r⟩,t,s⟩
  obtain ⟨hw,he,_⟩ := layout_ok ha hi
  exact mem_paths.mpr ⟨he,hw.valid.2.2⟩

theorem pack_inj (ha : Alphabet M a) : Set.InjOn (pack a) ↑(layout M a) := by
  rintro ⟨⟨p,r⟩,t,s⟩ hi ⟨⟨q,b⟩,u,v⟩ hj he
  obtain ⟨h,_,ht,lt,ls⟩ := layout_ok ha hi
  obtain ⟨g,_,hu,lu,lv⟩ := layout_ok ha hj
  change assemble a t s = assemble a u v at he
  rw [he] at h
  obtain ⟨rfl,rfl⟩ := h.unique g ht hu
  subst p q r b
  rfl

theorem pack_surj (ha : Alphabet M (x :: a)) :
    Set.SurjOn (pack a) ↑(layout M a) ↑(paths 1 a) := by
  intro w hw
  obtain ⟨rfl,hv⟩ := mem_paths.mp hw
  have hh : 0 < width 1 w := width_pos (.inl (by decide))
  obtain ⟨t,s,h,hs⟩ := Weave.decompose hv (width 1 w - 1) (by omega)
  have he := h.sizes
  refine ⟨⟨(_, _),t,s⟩,mem_pieces.mpr ⟨h.parts,
    mem_closed.mpr ⟨rfl,h.valid.1,by omega⟩,
    mem_paths.mpr ⟨rfl,h.valid.2.1⟩,h.compat ha⟩,h.is_assembled ha.cons.2.2.nodup⟩

theorem history_split (ha : Alphabet M (x :: a)) (f : View → ℤ) :
    ∑ w ∈ closed (x::a), f (hist M w) =
    ∑ i ∈ splits a, ∑ t ∈ closed i.1, ∑ s ∈ paths 0 i.2,
      if high i.2 < stop M t then f (glue x i.2 (hist M t) (openPart M i.2 s)) else 0 := by
  rw [closed_cons,sum_image (fun _ _ _ _ h => close_injective x h)]
  symm
  rw [← sum_pieces a closed (paths 0) (stop M)
    (fun r t s => f (glue x r (hist M t) (openPart M r s)))]
  apply sum_nbij (pack a) (pack_ok ha.cons.2.2)
    (pack_inj ha.cons.2.2) (pack_surj ha)
  rintro ⟨⟨p,r⟩,t,s⟩ hi
  obtain ⟨hw,he,ht,_,rfl⟩ := layout_ok ha.cons.2.2 hi
  exact congrArg f (hw.glue_hist (by rw [he]; exact ha) ht).symm

end PoweredCatalan
