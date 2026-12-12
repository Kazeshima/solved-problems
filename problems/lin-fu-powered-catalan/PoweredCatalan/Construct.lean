import PoweredCatalan.Rebuild

/-! The history encoding of actual inversion sequences. -/

namespace PoweredCatalan

def unroll : Trace → Word
  | [] => [0]
  | (_,o)::s => 0 :: decorate (unroll s) (stencil (width 1 s) o)

def suffix (s : Trace) (o : Op) := decorate (unroll s) (stencil (width 1 s) o)

def Inv (w : Word) : Prop := Bound 0 w ∧ No110 w

variable {o : Op} {x k : ℕ} {s t : Trace} {u w : Word} {a : Word}

theorem count_zero (u : Word) : (mask u).count 0 = u.count 0 := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    cases y with
    | zero => simp [mask] at ih ⊢
    | succ y => cases y <;> simp [mask] at ih ⊢

theorem unroll_nil : Inv [0] := by
  refine ⟨⟨by decide,trivial⟩,?_⟩
  rw [No110.zero]
  intro a b h
  have hh := h.subset (List.Mem.head _)
  simp at hh

theorem unroll_zero (hs : Walk 1 s) : (unroll s).count 0 = width 1 s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    obtain ⟨_,hh⟩ := recover_parts (stencil_binary (width 1 s) o)
      ((stencil_length hs.2).trans (ih hs.1).symm)
    rw [unroll,List.count_cons_self,← count_zero,hh,zeros_stencil]
    rfl

theorem unpack (hs : Walk 1 s) (ho : Fits (width 1 s) o) :
    down (suffix s o) = unroll s ∧ mask (suffix s o) = stencil (width 1 s) o :=
  recover_parts (stencil_binary _ _) ((stencil_length ho).trans (unroll_zero hs).symm)

theorem unroll_valid (hs : Walk 1 s) : Inv (unroll s) ∧ (unroll s).length = s.length + 1 := by
  induction s with
  | nil => exact ⟨unroll_nil,rfl⟩
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
    obtain ⟨⟨hv,hn⟩,hl⟩ := ih hs.1
    change Inv (0 :: suffix s o) ∧ _
    rw [Inv,Bound,Bound.pred,No110.zero,No110.split,hd,hm]
    refine ⟨⟨⟨le_rfl,hv⟩,hn,stencil_legal _ _⟩,?_⟩
    change (suffix s o).length + 1 = _
    rw [← down_len,hd,hl]
    rfl

theorem unroll_inj (a : Word) : Set.InjOn unroll ↑(paths 1 a) := by
  intro s hi t hj he
  obtain ⟨rfl,hs⟩ := mem_paths.mp hi
  obtain ⟨hl,ht⟩ := mem_paths.mp hj
  clear hi hj
  induction s generalizing t with
  | nil =>
    have hh := List.length_eq_zero_iff.mp ((length_labels t).symm.trans (congrArg List.length hl))
    rw [hh]
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    cases t with
    | nil => simp at hl
    | cons v t =>
      rcases v with ⟨y,p⟩
      rw [labels_cons,labels_cons] at hl
      obtain ⟨rfl,hst⟩ := List.cons.inj hl
      simp only [Walk] at hs ht
      obtain ⟨hsd,hsm⟩ := unpack hs.1 hs.2
      obtain ⟨htd,htm⟩ := unpack ht.1 ht.2
      have hh : suffix s o = suffix t p := (List.cons.inj he).2
      rw [hh,htd] at hsd
      obtain rfl := ih hsd.symm hs.1 hst ht.1
      rw [hh,htm] at hsm
      obtain rfl := stencil_injective _ hsm
      rfl

theorem unroll_surj (a : Word) (hw : Inv w) (hl : w.length = a.length + 1) :
    ∃ s ∈ paths 1 a, unroll s = w := by
  induction a generalizing w with
  | nil =>
    cases w with
    | nil => simp at hl
    | cons u w =>
      have hh := hw.1.head
      subst u
      simp at hl
      subst w
      exact ⟨[],by simp [paths],rfl⟩
  | cons x a ih =>
    cases w with
    | nil => simp at hl
    | cons y u =>
      have hh := hw.1.head
      subst y
      obtain ⟨hb,hn⟩ := hw
      rw [Bound,Bound.pred] at hb
      rw [No110.zero,No110.split] at hn
      obtain ⟨s,hs,he⟩ := ih ⟨hb.2,hn.1⟩ (by rw [down_len]; simpa using hl)
      obtain ⟨o,ho,hm⟩ := stencil_exists (Binary.mask u) hn.2
      obtain ⟨ha,hv⟩ := mem_paths.mp hs
      have hk : (mask u).length = width 1 s := by rw [mask_length,← he,unroll_zero hv]
      rw [hk] at ho hm
      refine ⟨(x,o)::s,mem_paths.mpr ⟨by rw [labels_cons,ha],hv,ho⟩,?_⟩
      rw [unroll,hm,he,recovered_word]

end PoweredCatalan
