import Cycle.Reduction

/-!
# Arbitrarily many interspersed private letters

It suffices that erasing some letters private to their own source leaves a
partial injection. The reduction can be applied without erasing any letter.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

theorem edge_mem {a b : α} : (a,b) ∈ edges w ↔ [a,b] <:+: w := by
  induction w with
  | nil =>
    constructor
    · simp [edges]
    intro h
    have := h.length_le
    simp at this
  | cons c w ih =>
    cases w with
    | nil =>
      constructor
      · simp [edges]
      intro h
      have := h.length_le
      simp at this
    | cons d w =>
      rw [edges,List.mem_cons,ih]
      constructor
      · rintro (he | h)
        · simp at he
          exact ⟨[],w,by simp [he.1,he.2]⟩
        obtain ⟨s,t,hs⟩ := h
        exact ⟨c::s,t,by simp [hs]⟩
      rintro ⟨s,t,hs⟩
      cases s with
      | nil =>
        simp at hs
        exact Or.inl (Prod.ext hs.1 hs.2.1)
      | cons e s =>
        simp only [List.cons_append,List.cons.injEq] at hs
        exact Or.inr ⟨s,t,hs.2⟩

theorem edges_infix (hw : u <:+: w) {c : α × α} (hc : c ∈ edges u) : c ∈ edges w := by
  obtain ⟨a,b⟩ := c
  exact edge_mem.mpr ((edge_mem.mp hc).trans hw)

theorem Reversible.infix (hh : Reversible u v) {a b : List α}
    (ha : a <:+: u) (hb : b <:+: v) : Reversible a b := by
  have he (c : α × α) (hc : c ∈ edges a ++ edges b) : c ∈ edges u ++ edges v := by
    rcases List.mem_append.mp hc with h | h
    · exact List.mem_append_left _ (edges_infix ha h)
    exact List.mem_append_right _ (edges_infix hb h)
  exact fun c hc d hd => hh c (he c hc) d (he d hd)

theorem kept {f : α → Bool} (ha : u <:+: w) (hf : ∀ a ∈ u, f a = true) :
    u <:+: w.filter f := by
  obtain ⟨s,t,rfl⟩ := ha
  have hh : u.filter f = u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have he := hf x List.mem_cons_self
      have ht := ih (fun a h => hf a (List.mem_cons_of_mem _ h))
      simp [he,ht]
  exact ⟨s.filter f,t.filter f,by simp [hh]⟩

theorem private_erasures {f : α → Bool} (hk : ∀ a, a ∈ u → a ∈ v → f a = true)
    (hr : Reversible (u.filter f) (v.filter f)) : Hereditary u v := by
  intro a b ha hb hm
  exact hr.infix
    (kept ha (fun x hx => hk x (ha.subset hx) (hb.subset ((hm.alphabet x).mp hx))))
    (kept hb (fun x hx => hk x (ha.subset ((hm.alphabet x).mpr hx)) (hb.subset hx)))

theorem private_interval {f : α → Bool} (hk : ∀ a, a ∈ u → a ∈ v → f a = true)
    (hr : Reversible (u.filter f) (v.filter f)) (ha : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k :=
  (private_erasures hk hr).interval ha

end Hughes.Cycle
