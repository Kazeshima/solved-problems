import PoweredCatalan.Surgery

/-! Eligibility for a marked step is unchanged by inserting that step.
This includes an insertion at the minimum letter, which becomes the root. -/

namespace PoweredCatalan
open Op Finset
variable {M c x : ℕ} {a p r : Word} {w s t : Trace}

def starts (c : ℕ) (a : Word) : Finset Trace :=
  (paths c a).filter (fun w => c = 0 ∨ width c w = 1)

def threshold (M c : ℕ) (w : Trace) := if c = 0 then stop M w else pivot M w

def marks (M c : ℕ) (w : Trace) := flags (threshold M c w) w

theorem mem_starts : s ∈ starts c a ↔ labels s = a ∧ Walk c s ∧ (c = 0 ∨ width c s = 1) := by
  simp only [starts,mem_filter,mem_paths,and_assoc]

@[simp] theorem starts_one (a : Word) : starts 1 a = closed a := by
  simp [starts,closed]

@[simp] theorem starts_zero (a : Word) : starts 0 a = paths 0 a := by
  simp [starts]

theorem plant_mode (h : 0 < width c s) (ht : labels t = p) (hs : labels s = r) :
    plant c x t s ∈ starts c (p ++ x::r) ↔ t ++ s ∈ starts c (p++r) := by
  obtain ⟨hw,hv⟩ := plant_base (x:=x) t h
  have he : labels (plant c x t s) = p ++ x::r := by simp [plant,lab_append,ht,hs,unary]
  simp only [mem_starts,he,lab_append,ht,hs,hv,hw]

theorem plant_threshold (hh : s ≠ []) (M c x : ℕ) (t : Trace) :
    max x (threshold M c (plant c x t s)) = max x (threshold M c (t++s)) := by
  obtain ⟨_,_,hs,hhit⟩ := plant_scores M c x t s
  have h0 : plant c x t s ≠ [] := by simp [plant]
  have h1 : t++s ≠ [] := by simp [hh]
  rw [threshold,threshold,pivot,pivot,if_neg h0,if_neg h1,hs]
  split <;> omega

theorem plant_marks (hh : s ≠ []) (t : Trace) (hx : x < threshold M c (t++s)) :
    threshold M c (plant c x t s) = threshold M c (t++s) ∧
    marks M c (plant c x t s) = insert x (marks M c (t++s)) := by
  have he : threshold M c (plant c x t s) = threshold M c (t++s) := by
    have := plant_threshold hh M c x t
    omega
  exact ⟨he,by rw [marks,marks,he,plant_flags hx]⟩

theorem last_label (ha : Alphabet M (p ++ [x])) (hy : ∀ o, (x,o) ∈ w → flag o)
    (hw : w ∈ starts c (p++[x])) (hm : x < threshold M c w) : False := by
  obtain ⟨he,hv,_⟩ := mem_starts.mp hw
  obtain ⟨t,s,rfl,ht,hs⟩ := split_lab he
  cases s with
  | nil => simp at hs
  | cons z s =>
    rcases z with ⟨y,o⟩
    rw [labels_cons,List.cons.injEq] at hs
    have sn : s = [] := List.length_eq_zero_iff.mp (len_lab hs.2)
    have heq := hs.1
    subst y
    subst s
    have hf := hy o (by simp)
    have hfits := (suffix_walk t hv).2
    by_cases hz : c = 0
    · subst c
      cases o with
      | leaf => simp [flag] at hf
      | join i b r => simp [width,Fits] at hfits
    · have hlast : lastHit (t++[(x,o)]) ≤ x := by
        rcases hit_mem (t++[(x,o)]) with h|h
        · omega
        · rw [he,List.mem_append,List.mem_singleton] at h
          rcases h with h|h
          · exact ((List.pairwise_append.mp ha.1).2.2 _ h x (by simp)).le
          · exact h.le
      simp only [threshold,if_neg hz,pivot,List.append_eq_nil_iff,List.cons_ne_nil,
        and_false,if_false] at hm
      omega

theorem mark_plant (ha : Alphabet M (p ++ x::r)) (hw : w ∈ starts c (p++x::r))
    (hm : x ∈ marks M c w) :
    ∃ t s, labels t = p ∧ labels s = r ∧ s ≠ [] ∧ w = plant c x t s := by
  obtain ⟨hx,o,ho,hf⟩ := flags_mem.mp hm
  obtain ⟨he,hv,_⟩ := mem_starts.mp hw
  have hu : ∀ q, (x,q) ∈ w → flag q :=
    fun q hq => (letters_flag (he.symm ▸ ha.nodup) ho hq) ▸ hf
  have hr : r ≠ [] := by
    intro h
    subst r
    exact last_label ha hu hw hx
  obtain ⟨t,s,rfl,ht,hs⟩ := split_lab he
  cases s with
  | nil => simp at hs
  | cons z s =>
    rcases z with ⟨y,q⟩
    rw [labels_cons,List.cons.injEq] at hs
    obtain ⟨rfl,hs⟩ := hs
    have hh := flag_unique (x:=y) (suffix_walk t hv).2 (hu q (by simp))
    exact ⟨t,s,ht,hs,fun h => hr (hs.symm.trans (h ▸ rfl)),by rw [plant,hh]⟩

end PoweredCatalan
