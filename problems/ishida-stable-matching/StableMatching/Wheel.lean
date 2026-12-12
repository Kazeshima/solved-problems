import StableMatching.Holding

/-!
The chronological profile. Write n = m+1. Up to the last step, event i
uses proposer i mod n and receiver i mod m. The final event uses the
reserved receiver m. Proposers prefer earlier times while receivers
prefer later times. Unscheduled pairs come after every scheduled pair.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching

structure Wheel where
  m : ℕ
  pos : 0 < m
  stop : ℕ
  low : m ≤ stop
  high : stop ≤ (m+1)*m

namespace Wheel
variable (W : Wheel) {i j : ℕ}

def event (i : ℕ) : Event (W.m+1) :=
  (⟨i % (W.m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
   if i = W.stop then Fin.last W.m else
     ⟨i % W.m, Nat.lt_succ_of_lt (Nat.mod_lt _ W.pos)⟩)

theorem row (i : ℕ) : (W.event i).1.val = i % (W.m+1) := rfl

theorem col (hi : i < W.stop) : (W.event i).2.val = i % W.m := by
  simp [event, ne_of_lt hi]

theorem last_col : (W.event W.stop).2.val = W.m := by
  simp [event]

theorem inj (hi : i ≤ W.stop) (hj : j ≤ W.stop)
    (h : W.event i = W.event j) : i = j := by
  have hp := congrArg (fun e : Event (W.m+1) => e.1.val) h
  have hr := congrArg (fun e : Event (W.m+1) => e.2.val) h
  change (W.event i).2.val = (W.event j).2.val at hr
  rcases hi.eq_or_lt with rfl | hi
  · rcases hj.eq_or_lt with rfl | hj
    · rfl
    · rw [W.last_col, W.col hj] at hr
      have := Nat.mod_lt j W.pos
      omega
  · rcases hj.eq_or_lt with rfl | hj
    · rw [W.col hi, W.last_col] at hr
      have := Nat.mod_lt i W.pos
      omega
    · rw [W.col hi, W.col hj] at hr
      have hc : (W.m+1).Coprime W.m := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hp,hr⟩).eq_of_lt_of_lt
        (hi.trans_le W.high) (hj.trans_le W.high)

/-- Equal residues at distinct times require at least one full period. -/
theorem period {a b d : ℕ} (h : a % d = b % d) (hlt : a < b) : a+d ≤ b := by
  by_contra hn
  have he : b ≡ a [MOD d] := h.symm
  exact (not_le_of_gt hlt) (he.le_of_lt_add (by omega))

def time (e : Event (W.m+1)) : ℕ :=
  if h : ∃ t, t ≤ W.stop ∧ W.event t = e then Classical.choose h
  else W.stop + 1 + e.1.val + e.2.val

theorem time_event (hi : i ≤ W.stop) : W.time (W.event i) = i := by
  have h : ∃ t, t ≤ W.stop ∧ W.event t = W.event i := ⟨i, hi, rfl⟩
  rw [time, dif_pos h]
  exact W.inj (Classical.choose_spec h).1 hi (Classical.choose_spec h).2

theorem event_time {e : Event (W.m+1)} (he : W.time e ≤ W.stop) :
    W.event (W.time e) = e := by
  unfold time at he ⊢
  split
  · rename_i h
    exact (Classical.choose_spec h).2
  · rename_i h
    rw [dif_neg h] at he
    omega

private theorem score_inj {e f : Event (W.m+1)} (heq : W.time e = W.time f)
    (h : e.1 = f.1 ∨ e.2 = f.2) : e = f := by
  by_cases he : W.time e ≤ W.stop
  · exact (W.event_time he).symm.trans
      ((congrArg W.event heq).trans (W.event_time (heq ▸ he)))
  have aux : ∀ a, ¬ W.time a ≤ W.stop →
      W.time a = W.stop + 1 + a.1.val + a.2.val := by
    intro a ha
    unfold time
    split
    · rename_i h
      rw [time, dif_pos h] at ha
      exact False.elim (ha (Classical.choose_spec h).1)
    · rfl
  have hf : ¬ W.time f ≤ W.stop := by omega
  rw [aux e he, aux f hf] at heq
  rcases h with hp | hr
  · apply Prod.ext hp
    rw [hp] at heq
    exact Fin.ext (by omega)
  · apply Prod.ext _ hr
    rw [hr] at heq
    exact Fin.ext (by omega)

def market : Market (W.m+1) where
  ask := W.time
  keep := W.time
  ask_inj := fun h heq => W.score_inj heq (.inl h)
  keep_inj := fun h heq => W.score_inj heq (.inr h)

def segment (k : ℕ) : History (W.m+1) := (range k).image W.event

theorem mem_segment {k : ℕ} {e : Event (W.m+1)} :
    e ∈ W.segment k ↔ ∃ i < k, W.event i = e := by
  simp [segment]

theorem segment_step (k : ℕ) : W.segment (k+1) = insert (W.event k) (W.segment k) := by
  simp [segment, range_add_one]

theorem segment_card {k : ℕ} (hk : k ≤ W.stop+1) : (W.segment k).card = k := by
  have hs : Set.InjOn W.event (↑(range k) : Set ℕ) := by
    intro a ha b hb he
    have := mem_range.mp ha
    have := mem_range.mp hb
    exact W.inj (by omega) (by omega) he
  rw [segment, card_image_of_injOn hs, card_range]

theorem segment_mono (h : i ≤ j) : W.segment i ⊆ W.segment j :=
  image_subset_image (range_mono h)

theorem earlier_time {e : Event (W.m+1)} (hj : j ≤ W.stop)
    (he : W.market.Earlier e (W.event j)) : W.time e + (W.m+1) ≤ j := by
  have hl : W.time e < W.time (W.event j) := he.2
  rw [W.time_event hj] at hl
  have hr := congrArg Fin.val he.1
  rw [← W.event_time (hl.le.trans hj)] at hr
  exact period hr hl

theorem fresh (hj : j ≤ W.stop) : W.event j ∉ W.segment j := by
  intro h
  obtain ⟨i, hi, he⟩ := W.mem_segment.mp h
  exact hi.ne (W.inj (hi.le.trans hj) hj he)

/-- The offer at i is beaten at i+m, one step before its sender
acts again at i+m+1. -/
theorem enabled (hj : j ≤ W.stop) : W.market.Ready (W.segment j) (W.event j) := by
  intro e he
  have hl := W.earlier_time hj he
  have ht : W.time e < W.stop := by omega
  have htm : W.time e + W.m < W.stop := by omega
  have htime := W.event_time ht.le
  refine ⟨W.mem_segment.mpr ⟨W.time e, by omega, htime⟩,
    W.event (W.time e + W.m), W.mem_segment.mpr ⟨_, by omega, rfl⟩, ?_, ?_⟩
  · apply Fin.ext
    have heq : e.2.val = W.time e % W.m := by
      exact (congrArg (fun x => x.2.val) htime).symm.trans (W.col ht)
    rw [W.col htm, heq, Nat.add_mod_right]
  · change W.time e < W.time _
    rw [W.time_event htm.le]
    have := W.pos
    omega

theorem reachable {k : ℕ} (hk : k ≤ W.stop+1) : W.market.Reach (W.segment k) := by
  induction k with
  | zero => simp [segment]; exact .start
  | succ k ih =>
    rw [W.segment_step]
    exact .step (ih (by omega)) (W.fresh (by omega)) (W.enabled (by omega))

theorem terminal : W.market.Terminal (W.segment (W.stop+1)) := by
  apply (W.reachable (Nat.le_refl _)).terminal_of_covered
  intro r
  by_cases hr : r.val < W.m
  · have ht : r.val < W.stop := by have := W.low; omega
    refine ⟨W.event r.val, W.mem_segment.mpr ⟨_, by omega, rfl⟩, ?_⟩
    exact Fin.ext ((W.col ht).trans (Nat.mod_eq_of_lt hr))
  · exact ⟨W.event W.stop, W.mem_segment.mpr ⟨_, by omega, rfl⟩,
      Fin.ext (W.last_col.trans (by omega))⟩

theorem first_eq : W.market.first = W.segment (W.m+1) := by
  have ht := W.low
  have hs : W.segment (W.m+1) ⊆ W.market.first := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := W.mem_segment.mp he
    apply Market.mem_first.mpr
    rintro ⟨f, hf⟩
    have := W.earlier_time (by omega) hf
    omega
  exact (eq_of_subset_of_card_le hs (by rw [Market.first_card, W.segment_card (by omega)])).symm

end Wheel
end StableMatching
