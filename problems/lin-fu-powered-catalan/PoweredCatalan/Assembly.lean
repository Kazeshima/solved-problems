import PoweredCatalan.Weave

/-! Reconstruction for a prescribed split of a sorted alphabet. -/

namespace PoweredCatalan
open Op

def onRight (s : Trace) : Op → Op
  | leaf => leaf
  | join i b r => join (width 0 s + i) b r

def onLeft (t : Trace) : Op → Op
  | leaf => leaf
  | join i b r => join i b (r + width 1 t)

def assemble : Word → Trace → Trace → Trace
  | [], _, _ => []
  | x::a, t, s =>
    if x ∈ labels t then
      (x, onRight s (t.headD (0,leaf)).2) :: assemble a t.tail s
    else
      (x, onLeft t (s.headD (0,leaf)).2) :: assemble a t s.tail

def compatible (M : ℕ) (t : Trace) (r : Word) : Prop := ∀ y ∈ r, y < stop M t

variable {p r a : Word} {M x : ℕ} {t s w : Trace}

theorem compatible_tail {o : Op} (h : compatible M ((x,o)::t) r) : compatible M t r := by
  intro y hy
  have hh := h y hy
  rw [stop] at hh
  split at hh <;> omega

theorem Shard.assemble_ok (h : Shard p r a) (ha : Alphabet M a)
    (lt : labels t = p) (ls : labels s = r)
    (ht : Walk 1 t) (hs : Walk 0 s) (hc : compatible M t r) :
    Weave t s (assemble a t s) ∧ labels (assemble a t s) = a := by
  induction h generalizing t s with
  | nil =>
    have et := List.length_eq_zero_iff.mp ((length_labels t).symm.trans (congrArg List.length lt))
    have es := List.length_eq_zero_iff.mp ((length_labels s).symm.trans (congrArg List.length ls))
    subst t s
    exact ⟨.nil,rfl⟩
  | @left x p r a h ih =>
    cases t with
    | nil => simp at lt
    | cons z t =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons.injEq] at lt
      obtain ⟨rfl,lt⟩ := lt
      rw [Walk] at ht
      obtain ⟨hg,he⟩ := ih ha.cons.2.2 lt ls ht.1 hs (compatible_tail hc)
      rw [assemble,if_pos (by simp)]
      refine ⟨?_,by rw [labels_cons]; exact congrArg _ he⟩
      cases o with
      | leaf =>
        have hh : s = [] := by
          cases s with
          | nil => rfl
          | cons z s =>
            rcases z with ⟨u,i⟩
            have hz : u ∈ r := by rw [← ls]; simp
            have hu := ha.cons.2.1 u (h.subRight.subset hz)
            have hv := hc _ hz
            rw [stop,if_pos rfl] at hv
            omega
        subst s
        exact .first _ hg
      | join i b r => exact .right _ _ _ _ hg ht.2
  | @right x p r a h ih =>
    cases s with
    | nil => simp at ls
    | cons z s =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons.injEq] at ls
      obtain ⟨rfl,ls⟩ := ls
      rw [Walk] at hs
      obtain ⟨hg,he⟩ := ih ha.cons.2.2 lt ls ht hs.1
        (fun i hi => hc _ (.tail _ hi))
      have hn : y ∉ labels t := fun hy =>
        (Nat.lt_irrefl y) (ha.cons.2.1 y (h.subLeft.subset (lt ▸ hy)))
      rw [assemble,if_neg hn]
      refine ⟨?_,by rw [labels_cons]; exact congrArg _ he⟩
      cases o with
      | leaf => exact .birth _ hg
      | join i b r => exact .left _ _ _ _ hg hs.2

namespace Weave

theorem fresh (h : Weave t s w) (ha : (x::labels w).Nodup) : x ∉ labels t :=
  fun hx => (List.nodup_cons.mp ha).1 (h.parts.subLeft.subset hx)

theorem is_assembled (h : Weave t s w) (ha : (labels w).Nodup) :
    assemble (labels w) t s = w := by
  induction h with
  | nil => rfl
  | first x h ih =>
    rw [labels_cons,assemble,if_pos (by simp)]
    exact congrArg (_ :: ·) (ih (List.nodup_cons.mp ha).2)
  | birth x h ih =>
    rw [labels_cons,assemble,if_neg (h.fresh ha)]
    exact congrArg (_ :: ·) (ih (List.nodup_cons.mp ha).2)
  | right x _ _ _ h _ ih =>
    rw [labels_cons,assemble,if_pos (by simp)]
    exact congrArg (_ :: ·) (ih (List.nodup_cons.mp ha).2)
  | left x _ _ _ h _ ih =>
    rw [labels_cons,assemble,if_neg (h.fresh ha)]
    exact congrArg (_ :: ·) (ih (List.nodup_cons.mp ha).2)

theorem admissible (h : Weave t s w) (ha : Alphabet M (labels w)) :
    compatible M t (labels s) := by
  induction h with
  | nil => simp [compatible]
  | first => simp [compatible]
  | birth x h ih =>
    intro i hi
    have hh := stop_lt (ha.sub (h.parts.subLeft.cons₂ x))
    rcases List.mem_cons.mp hi with rfl|e
    · exact hh
    · exact ih ha.cons.2.2 i e
  | right x i b r h hv ih =>
    simpa [compatible,stop] using ih ha.cons.2.2
  | left x _ _ _ h _ ih =>
    intro i hi
    have hh := stop_lt (ha.sub (h.parts.subLeft.cons₂ x))
    rcases List.mem_cons.mp hi with rfl|e
    · exact hh
    · exact ih ha.cons.2.2 i e

end Weave
end PoweredCatalan
