import Transition.Lock

/-!
# Exterior witnesses

A charged expansion starts immediately with a new y. In one orientation
the preceding x block joins that first run. In the other orientation
a reserved native x guarantees its own run.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

theorem Tight.front (h : Tight y V S q d) (hv : V.head? ≠ some y)
    (hs : S.head?=some y) (A : List α) : Insert d (A++run y q) V (A++S) := by
  cases h with
  | last => contradiction
  | @gap v w p d a b t ht he =>
    cases a with
    | succ a => simp [run_succ] at hv
    | zero =>
      cases b with
      | zero => exact False.elim (ht (Option.some.inj hs))
      | succ b =>
        have hh := cons_base he.slots t
        rw [run_add y (b+1)]
        simpa [occupied,Nat.add_comm 1] using Insert.step [] (A++run y (b+1)) hh

theorem LastBlock.finish (h : LastBlock d V A S) : Insert (d+1) V A S := by
  obtain ⟨L,T,R,rfl,rfl,he⟩ := h
  simpa using append_group he R []

private theorem suffix_cost (m r : Mask α) :
    starts false r ≤ starts false (m++r) := by
  induction m with
  | nil => simp
  | cons g m ih =>
    obtain ⟨c,z⟩ := g
    have := (starts_mono (m++r)).2
    cases c <;> simp [starts,toll] <;> omega

theorem exact_edge (h : Tight y V (y::S) (q+1) d) (hd : 0<d)
    (hv : V.head? ≠ some y) (hs : Locked x y p 0 V (run x p++y::S)) :
    Exact d (run x p++run y (q+1)) V (run x p++y::S) := by
  refine exact_by_masks (h.front hv rfl (run x p)) hd (Nat.le_refl _) ?_
  intro m hm hb hw
  obtain ⟨a,b,rfl,ha,hb'⟩ := inserted_focus (l:=run x p) (y:=y) (r:=run y q)
    (by simpa [run_succ] using hm : ins m=_)
  have he := hs (base a) (base b) (showWord a) (showWord b)
    (by simpa [base] using hb.symm) (by simpa using hw.symm)
    (by rw [←ha]; exact mask_weave a)
  have h₁ : base b = V := by simpa [base,show readSide false a=[] from he.1] using hb
  have h₂ : showWord b=S := by simpa [he.2] using hw
  have hh := h.pay (m:=(true,y)::b) (by simpa [ins,run_succ] using hb') (by exact h₁)
    (by simp [h₂])
  have hg := (starts_mono ((true,y)::b).reverse).1
  rw [starts_flip _ x] at hg
  have := suffix_cost a ((true,y)::b)
  omega

theorem exact_base_edge (h : Tight y V (y::S) (q+1) d)
    (hs : Locked x y p 1 (x::V) (run x (p+1)++y::S)) :
    Exact (d+1) (x::V) (run x p++run y (q+1)) (run x (p+1)++y::S) := by
  have hi := prepend_base (h.attach [x]).finish (run x p)
  refine exact_by_masks (by simpa [run_end] using hi) (Nat.succ_pos d) (Nat.le_refl _) ?_
  intro m hm hb hw
  obtain ⟨a,b,rfl,ha,hb'⟩ := base_focus (l:=run x p) (y:=y) (r:=run y q)
    (by simpa [run_succ] using hb : base m=_)
  have he := hs (ins a) (ins b) (showWord a) (showWord b)
    (by simpa [ins] using hm.symm) (by simpa using hw.symm)
    (by rw [←ha]; exact (mask_weave a).swap)
  have h₁ : ins b=V := by simpa [ins,show readSide true a=[x] from he.1] using hm
  have h₂ : showWord b=S := by simpa [he.2] using hw
  have hh := h.expansion.dual_lower false (m:=(false,y)::b) (n:=[]) (t:=0)
    (by simp [h₂]) (by exact h₁) (by
      intro z hz
      have ht : base ((false,y)::b) = run y (q+1) := by simpa [base,run_succ] using hb'
      exact run_mem (ht ▸ hz)) (Or.inl rfl)
  simp [starts,toll] at hh
  have hg := starts_positive (m:=a) (by simp [he.1])
  rw [starts_cut]
  omega

variable {side : Bool}

theorem edge_degree (h : Tight y V (y::S) q (k-fee side)) (hk : 2≤k) (hq : 0<q)
    (hv : V.head? ≠ some y) (hs : Locked x y p (fee side)
      (run x (fee side)++V) (run x (p+fee side)++y::S)) :
    Degree side x y p q (run x (fee side)++V) k := by
  cases q with
  | zero => omega
  | succ q =>
    cases side
    · simp [fee,Degree] at h hs ⊢
      exact ⟨_,exact_edge h (by omega) hv hs⟩
    · simp [fee,Degree] at h hs ⊢
      exact ⟨_,by simpa [show k-1+1=k by omega] using exact_base_edge h hs⟩

end Hughes.Gap.Transition
