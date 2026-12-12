import LastEntry.Bills

/-! Express a history sum using exactly the marked view available from
the joint distribution in the companion project. -/

namespace LastEntry
open PoweredCatalan Op Finset
variable {M x t : ℕ} {w s v : Trace} {o : Op}

theorem flag_tick (o : Op) (h : flag o) : tick o = 1 := by
  cases o with
  | leaf => contradiction
  | join i d r => cases i <;> cases d <;> simp_all [flag,tick]

theorem flag_count (t x : ℕ) (o : Op) (h : x ∉ labels w) :
    (flags (t+1) ((x,o)::w)).card =
      (flags (t+1) w).card + if x ≤ t ∧ flag o then 1 else 0 := by
  have hn : x ∉ flags (t+1) w := fun hh =>
    h (List.mem_toFinset.mp (flags_subset _ _ hh))
  simp only [flags,Nat.lt_succ_iff,and_comm]
  split
  · exact card_insert_of_not_mem hn
  · simp

theorem flag_bound (h : (labels w).Nodup) (t : ℕ) :
    (flags (t+1) w).card ≤ ticks w := by
  induction w with
  | nil => simp [flags]
  | cons e w ih =>
    rcases e with ⟨x,o⟩
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    specialize ih hs
    rw [flag_count t x o hn]
    simp only [ticks,total] at *
    split
    next ht => have := flag_tick o ht.2; omega
    · omega

theorem bill_formula (b z y : ℤ) (h : (labels w).Nodup) (ht : t < M) :
    bill b z y t w =
      if t < stop M w then z ^ hits w * y ^ adds w *
        b ^ (ticks w - (flags (t+1) w).card) else 0 := by
  induction w with
  | nil => simp [bill,stop,ht,hits,adds,ticks,flags,total]
  | cons e w ih =>
    rcases e with ⟨x,o⟩
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    have hu := flag_bound hs t
    rw [bill,ih hs,stop,flag_count t x o hn]
    by_cases hw : t < stop M w
    · by_cases hx : x ≤ t ∧ o = leaf
      · obtain ⟨hx,rfl⟩ := hx
        simp [not_lt.mpr hx,hx]
      have he : t < (if o = leaf then min x (stop M w) else stop M w) := by
        split
        next ho => exact lt_min (lt_of_not_ge (fun e => hx ⟨e,ho⟩)) hw
        · exact hw
      have hh : tick o + ticks w - ((flags (t+1) w).card + if x ≤ t ∧ flag o then 1 else 0) =
          (if decide (x ≤ t) ∧ flag o then 0 else tick o) +
            (ticks w - (flags (t+1) w).card) := by
        simp only [decide_eq_true_eq]
        split
        next hv => have := flag_tick o hv.2; omega
        · omega
      rw [if_pos he,if_pos hw,fee,if_neg (by simpa using hx)]
      change _ = z^(hit o + hits w) * y^(births o + adds w) *
        b^(tick o + ticks w - _)
      rw [hh,pow_add,pow_add,pow_add]; ring
    · have he : ¬ t < (if o = leaf then min x (stop M w) else stop M w) := by
        split <;> omega
      rw [if_neg hw,if_neg he,mul_zero]

def pay (b z y : ℤ) (t : ℕ) (d : View) : ℤ :=
  if t < d.top then z^d.l * y^d.a * b^(d.b - (d.bits.filter (· ≤ t)).card) else 0

theorem bill_view (b z y : ℤ) (h : (labels w).Nodup) (ht : t < M) :
    bill b z y t w = pay b z y t (observe true (hist M w)) := by
  rw [bill_formula b z y h ht]
  simp only [pay,observe,hist]
  split
  next hw =>
    have he := low_mono (Nat.succ_le_of_lt hw) w
    simp only [Nat.lt_succ_iff] at he
    rw [he]
  · rfl

end LastEntry
