import PoweredCatalan.Shard

/-!
The left factor of the permutation supplies the rightmost final unit.
The right factor supplies the other units. A birth in the former must
occur before any unit in the latter exists.
-/

namespace PoweredCatalan
open Op

inductive Weave : Trace → Trace → Trace → Prop
  | nil : Weave [] [] []
  | first (x : ℕ) {t w} : Weave t [] w →
      Weave ((x,leaf)::t) [] ((x,leaf)::w)
  | birth (x : ℕ) {t s w} : Weave t s w →
      Weave t ((x,leaf)::s) ((x,leaf)::w)
  | right (x i b r : ℕ) {t s w} : Weave t s w → i+b+r+1 = width 1 t →
      Weave ((x,join i b r)::t) s ((x,join (width 0 s + i) b r)::w)
  | left (x i b r : ℕ) {t s w} : Weave t s w → i+b+r+1 = width 0 s →
      Weave t ((x,join i b r)::s) ((x,join i b (r + width 1 t))::w)

def undo : ℕ → Trace → Trace × Trace
  | _, [] => ([],[])
  | 0, (x,leaf)::w =>
    let q := undo 0 w
    ((x,leaf)::q.1,q.2)
  | j+1, (x,leaf)::w =>
    let q := undo j w
    (q.1,(x,leaf)::q.2)
  | j, (x,join i b r)::w =>
    if j ≤ i then
      let q := undo j w
      ((x,join (i-j) b r)::q.1,q.2)
    else
      let q := undo (j+b) w
      (q.1,(x,join i b (j-i-1))::q.2)

variable {t s w : Trace}

namespace Weave

theorem parts (h : Weave t s w) : Shard (labels t) (labels s) (labels w) := by
  induction h with
  | nil => exact .nil
  | first x _ ih => exact .left x ih
  | birth x _ ih => exact .right x ih
  | right x _ _ _ _ _ ih => exact .left x ih
  | left x _ _ _ _ _ ih => exact .right x ih

theorem sizes (h : Weave t s w) : width 1 w = width 0 s + width 1 t := by
  induction h <;> simp only [width,act] at * <;> omega

theorem valid (h : Weave t s w) : Walk 1 t ∧ Walk 0 s ∧ Walk 1 w := by
  induction h with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | first _ _ ih => exact ⟨⟨ih.1,trivial⟩,ih.2.1,ih.2.2,trivial⟩
  | birth _ _ ih => exact ⟨ih.1,⟨ih.2.1,trivial⟩,ih.2.2,trivial⟩
  | right _ _ _ _ h hv ih =>
    refine ⟨⟨ih.1,hv⟩,ih.2.1,ih.2.2,?_⟩
    rw [Fits,h.sizes]
    omega
  | left _ _ _ _ h hv ih =>
    refine ⟨ih.1,⟨ih.2.1,hv⟩,ih.2.2,?_⟩
    rw [Fits,h.sizes]
    omega

theorem recovered (h : Weave t s w) : undo (width 0 s) w = (t,s) := by
  induction h with
  | nil => rfl
  | first _ _ ih => simp only [width] at ih; simp [width,undo,ih]
  | birth _ _ ih => simp [width,act,undo,ih]
  | right x i b r h hv ih =>
    rw [undo,if_pos (Nat.le_add_right _ _)]
    simp [ih]
  | left x i b r h hv ih =>
    simp only [width,act,undo,show ¬ i+r+1 ≤ i by omega,
      if_false,show i+r+1+b = _ from (by omega : i+r+1+b=i+b+r+1),hv,ih]
    simp
    omega

theorem decompose (hw : Walk 1 w) (j : ℕ) (hj : j < width 1 w) :
    ∃ t s, Weave t s w ∧ width 0 s = j := by
  induction w generalizing j with
  | nil =>
    simp only [width] at hj
    exact ⟨[],[],.nil,by simp [width]; omega⟩
  | cons z w ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hw
    rw [width] at hj
    cases o with
    | leaf =>
      rw [act] at hj
      cases j with
      | zero =>
        obtain ⟨t,s,h,hs⟩ := ih hw.1 0 (width_pos (.inl (by decide)))
        obtain rfl := width_zero.mp hs
        exact ⟨_,_,.first x h,rfl⟩
      | succ j =>
        obtain ⟨t,s,h,hs⟩ := ih hw.1 j (by omega)
        exact ⟨_,_,.birth x h,by simp [width,act,hs]⟩
    | join i b r =>
      obtain ⟨hw,hf⟩ := hw
      rw [Fits] at hf
      rw [act] at hj
      by_cases hh : j ≤ i
      · obtain ⟨t,s,h,hs⟩ := ih hw j (by omega)
        have hk := h.sizes
        have hg := right x (i-j) b r h (by omega)
        rw [show width 0 s + (i-j) = i by omega] at hg
        exact ⟨_,_,hg,hs⟩
      · obtain ⟨t,s,h,hs⟩ := ih hw (j+b) (by omega)
        have hk := h.sizes
        have hg := left x i b (j-i-1) h (by omega)
        rw [show j-i-1 + width 1 t = r by omega] at hg
        exact ⟨_,_,hg,by rw [width,act]; omega⟩

theorem unique (h : Weave t s w) {u v : Trace} (g : Weave u v w)
    (ht : width 1 t = 1) (hu : width 1 u = 1) : t = u ∧ s = v := by
  have hh := h.sizes
  have hg := g.sizes
  have he := h.recovered
  rw [show width 0 s = width 0 v by omega, g.recovered] at he
  exact Prod.mk.inj he.symm

end Weave
end PoweredCatalan
