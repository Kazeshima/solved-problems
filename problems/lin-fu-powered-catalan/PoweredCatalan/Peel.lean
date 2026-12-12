import PoweredCatalan.Paths

/-! Inversion sequences, 110-avoidance and the two projections obtained
by decreasing every positive entry and by erasing entries above one. -/

namespace PoweredCatalan

def Bound : ℕ → Word → Prop
  | _, [] => True
  | k, u::w => u ≤ k ∧ Bound (k+1) w

def No110 (w : Word) : Prop :=
  ∀ a b : ℕ, [a,a,b].Sublist w → b < a → False

def down (w : Word) : Word := w.map Nat.pred

def mask (w : Word) : Word := w.filter (· ≤ 1)

def Binary (w : Word) : Prop := ∀ i ∈ w, i ≤ 1

variable {x y k a b : ℕ} {u w : Word}

theorem Bound.pred : Bound (k+1) u ↔ Bound k (down u) := by
  induction u generalizing k with
  | nil => exact Iff.rfl
  | cons x u ih =>
    change Bound (k+1) (x::u) ↔ Bound k (x.pred :: down u)
    rw [Bound,Bound,ih,Nat.pred_eq_sub_one,and_congr_left_iff]
    intro _
    omega

theorem Bound.head (h : Bound 0 (x::u)) : x = 0 := by
  rw [Bound] at h
  exact Nat.eq_zero_of_le_zero h.1

theorem No110.zero : No110 (0 :: w) ↔ No110 w := by
  constructor
  · intro h a b g
    exact h a b (.cons 0 g)
  · intro h a b g hb
    rcases List.sublist_cons_iff.mp g with e|⟨_,e,_⟩
    · exact h a b e hb
    · have hh := (List.cons.inj e).1
      omega

theorem No110.proj (h : No110 w) : No110 (down w) := by
  intro a b g hb
  obtain ⟨p,hp,e⟩ := List.sublist_map_iff.mp g
  have he := e.symm
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at he
  obtain ⟨x,s,rfl,hx,y,t,rfl,hy,z,r,rfl,hz,rfl⟩ := he
  simp only [Nat.pred_eq_sub_one] at hx hy hz
  have hxy : x = y := by omega
  subst y
  exact h _ _ hp (by omega)

theorem No110.split : No110 w ↔ No110 (down w) ∧ No110 (mask w) := by
  constructor
  · intro h
    exact ⟨h.proj,fun a b g => h a b (g.trans List.filter_sublist)⟩
  · rintro ⟨d,m⟩ a b h hb
    by_cases ha : a = 1
    · subst a
      have hh : b = 0 := by omega
      subst b
      exact m 1 0 (by simpa [mask] using (h.filter (fun z => decide (z ≤ 1)))) hb
    · exact d a.pred b.pred (h.map Nat.pred) (by simp only [Nat.pred_eq_sub_one]; omega)

theorem Binary.mask (w : Word) : Binary (PoweredCatalan.mask w) := by
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem Binary.clean (h : Binary w) : No110 w ↔ ¬ [1,1,0].Sublist w := by
  constructor
  · exact fun g e => g _ _ e (by decide)
  · intro g a b e hb
    have hh := h a (e.subset (.head _))
    have ha : a = 1 := by omega
    have hz : b = 0 := by omega
    subst a b
    exact g e

theorem mask_length (w : Word) : (mask w).length = (down w).count 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | zero => simp [mask,down] at ih ⊢; exact ih
    | succ y =>
      cases y <;> simp [mask,down,List.count_cons] at ih ⊢ <;> exact ih

theorem mem_mask_one : 1 ∈ mask w ↔ 1 ∈ w := by simp [mask]

theorem mem_down {i : ℕ} (hi : 0 < i) : i ∈ down w ↔ i+1 ∈ w := by
  rw [down,List.mem_map]
  constructor
  · rintro ⟨j,h,e⟩
    rw [Nat.pred_eq_sub_one] at e
    rw [show i+1 = j by omega]
    exact h
  · exact fun h => ⟨_,h,rfl⟩

end PoweredCatalan
