import LastEntry.Weaving

/-! Any nonempty suffix of the final units can be taken as the
component containing the initial unit. -/

namespace LastEntry
open PoweredCatalan Finset

abbrev layouts (M : ℕ) (a : Word) := pieces a (paths 1) (paths 0) (stop M)
abbrev Cut := (_w : Trace) × ℕ
def cutsOf (a : Word) : Finset Cut :=
  (paths 1 a).sigma (fun w => range (width 1 w))

def markCut (a : Word) (i : Joint Trace) : Cut :=
  ⟨pack a i,width 1 i.2.1 - 1⟩

variable {M t : ℕ} {a p l : Word} {u v w : Trace}

theorem upgrade (ha : Alphabet M a) (t : ℕ) :
    Alphabet (max M (t+1)) a :=
  ⟨ha.1,fun _ hi => ⟨(ha.2 _ hi).1,lt_of_lt_of_le (ha.2 _ hi).2 (le_max_left _ _)⟩⟩

theorem ok_layout (ha : Alphabet M a)
    (hi : (⟨(p,l),(u,v)⟩ : Joint Trace) ∈ layouts M a) :
    Weave u v (assemble a u v) ∧ labels (assemble a u v) = a ∧
    labels u = p ∧ labels v = l := by
  obtain ⟨h,hu,hv,ht⟩ := mem_pieces.mp hi
  obtain ⟨he,hg⟩ := mem_paths.mp hu
  obtain ⟨hf,hh⟩ := mem_paths.mp hv
  obtain ⟨hw,hl⟩ := h.assemble_ok ha he hf hg hh
    (fun i h => lt_of_le_of_lt (le_high h) ht)
  exact ⟨hw,hl,he,hf⟩

theorem cut_valid (ha : Alphabet M a) (i : Joint Trace) (hi : i ∈ layouts M a) :
    markCut a i ∈ cutsOf a := by
  rcases i with ⟨⟨p,l⟩,u,v⟩
  obtain ⟨hh,he,_⟩ := ok_layout ha hi
  rw [cutsOf,markCut,mem_sigma,mem_range]
  refine ⟨mem_paths.mpr ⟨he,hh.valid.2.2⟩,?_⟩
  change width 1 u - 1 < width 1 (assemble a u v)
  have := width_pos (s:=u) (.inl (by decide : 0 < 1))
  rw [hh.sizes]; omega

theorem cut_inj (ha : Alphabet M a) :
    Set.InjOn (markCut a) ↑(layouts M a) := by
  rintro ⟨⟨p,l⟩,u,v⟩ hi ⟨⟨d,f⟩,s,w⟩ hj e
  obtain ⟨hu,_,pu,pv⟩ := ok_layout ha hi
  obtain ⟨hs,_,ps,pw⟩ := ok_layout ha hj
  have he : assemble a u v = assemble a s w := congrArg Sigma.fst e
  have ht : width 1 u - 1 = width 1 s - 1 := congrArg (fun c : Cut => c.2) e
  have upos := width_pos (s:=u) (.inl (by decide : 0 < 1))
  have spos := width_pos (s:=s) (.inl (by decide : 0 < 1))
  rw [he] at hu
  have hw : width 0 v = width 0 w := by have := hu.sizes; have := hs.sizes; omega
  have hr := hu.recovered
  rw [hw,hs.recovered] at hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
  subst p l d f
  rfl

theorem cut_surj (ha : Alphabet M a) (hM : 0 < M) :
    Set.SurjOn (markCut a) ↑(layouts M a) ↑(cutsOf a) := by
  rintro ⟨w,j⟩ hi
  obtain ⟨hw,hj⟩ := mem_sigma.mp hi
  change w ∈ paths 1 a at hw
  obtain ⟨rfl,hv⟩ := mem_paths.mp hw
  rw [mem_range] at hj
  change j < width 1 w at hj
  obtain ⟨u,v,h,he⟩ := Weave.decompose hv (width 1 w - (j+1)) (by omega)
  have hp := width_pos (s:=u) (.inl (by decide : 0 < 1))
  have hc : high (labels v) < stop M u := by
    have hu := ha.sub h.parts.subLeft
    have hb : 0 < stop M u := by
      rcases stop_mem M u with e|e
      · rw [e]; exact hM
      · exact (hu.2 _ e).1
    exact (high_test hb).mpr (h.admissible ha)
  have hh : width 1 u - 1 = j := by have := h.sizes; omega
  refine ⟨⟨(_, _),u,v⟩,mem_pieces.mpr ⟨h.parts,
    mem_paths.mpr ⟨rfl,h.valid.1⟩,mem_paths.mpr ⟨rfl,h.valid.2.1⟩,hc⟩,?_⟩
  change (⟨assemble (labels w) u v,width 1 u - 1⟩ : Cut) = ⟨w,j⟩
  rw [hh,h.is_assembled ha.nodup]

end LastEntry
