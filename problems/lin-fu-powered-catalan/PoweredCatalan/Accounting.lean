import PoweredCatalan.Boundary

/-! Accounting for every step under the two-component decomposition. -/

namespace PoweredCatalan
open Op Finset
variable {M d x : ℕ} {a : Word} {w s t : Trace}

theorem tick_other (i b r : ℕ) {k : ℕ} (hk : k ≠ 0) :
    tick (join (k+i) b r) + (if flag (join i b r) then 1 else 0) =
    tick (join i b r) := by
  cases i <;> cases b <;> simp [tick,flag,hk]

theorem hit_other (i b r : ℕ) (t : Trace) : hit (join i b (r + width 1 t)) = 0 := by
  have hh : 0 < width 1 t := width_pos (.inl (by decide))
  cases h : r + width 1 t with
  | zero => omega
  | succ => rfl

theorem flag_other (i b r : ℕ) {k : ℕ} (hk : k ≠ 0) :
    flag (join (k+i) b r) = false := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k => simp [Nat.succ_add,flag]

theorem fresh_card {w : Trace} (h : x ∉ labels w) (i b r d : ℕ) (hd : x < d) :
    (flags d ((x,join i b r)::w)).card =
    (flags d w).card + if flag (join i b r) then 1 else 0 := by
  have hn : x ∉ flags d w := fun hh => h (List.mem_toFinset.mp (flags_subset _ _ hh))
  simp only [flags,hd,and_true]
  split
  · exact card_insert_of_not_mem hn
  · simp

namespace Weave

theorem easy (h : Weave t s w) (M : ℕ) :
    hits w = hits t ∧ lastHit w = lastHit t ∧
    adds w = adds t + adds s ∧ stop M w = min (stop M t) (stop M s) := by
  induction h with
  | nil => simp [hits,adds,total,lastHit,stop]
  | first x h ih =>
    simp only [hits,adds,total,stop,births,hit,lastHit,if_true] at ih ⊢
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp [h1,h2,h3,h4, min_assoc]
  | birth x h ih =>
    simp only [hits,adds,total,stop,births,hit,lastHit] at ih ⊢
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp [h1,h2,h3,h4,min_left_comm,Nat.add_left_comm]
  | right x i b r h hv ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    cases r <;> simp [hits,adds,total,lastHit,hit,births,stop,h2,h4] at * <;> omega
  | left x i b r h hv ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [hits,adds,total] at h1 h3
    simp [hits,adds,total,lastHit,hit_other,births,stop,h1,h2,h3,h4]

theorem loss (h : Weave t s w) (ha : Alphabet M (labels w)) :
    ticks w + (flags (high (labels s)) t).card = ticks t + ticks s := by
  induction h with
  | nil => rfl
  | first _ h ih =>
    simp only [ticks,total,flags,flag,tick,Bool.false_eq_true,false_and,if_false,zero_add]
    exact ih ha.cons.2.2
  | birth x h ih =>
    rw [labels_cons,h.flags_high ha]
    simp only [ticks,total,tick,zero_add]
    exact ih ha.cons.2.2
  | @right x i b r t s w h hv ih =>
    have hh := ih ha.cons.2.2
    have nf := h.fresh ha.nodup
    by_cases hn : s = []
    · subst s
      simp only [width,labels_nil,high,flags,Nat.not_lt_zero,and_false,if_false,
        ticks,total,zero_add] at hh ⊢
      omega
    · have hq := h.above ha hn
      have hk := tick_other i b r (mt width_zero.mp hn)
      rw [fresh_card nf _ _ _ _ hq]
      simp only [ticks,total] at hh ⊢
      omega
  | left x i b r h hv ih =>
    rw [labels_cons,h.flags_high ha]
    have hh := ih ha.cons.2.2
    simp only [ticks,total,tick] at hh ⊢
    omega

end Weave
end PoweredCatalan
