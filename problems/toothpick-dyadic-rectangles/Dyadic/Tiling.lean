import Dyadic.Labels

namespace Sieve

variable {r i : ℕ} {u : List Dir} {x y : ℤ}

theorem rank_step (r : ℕ) : (2:ℤ)^(r+1) = 2*2^r := by
  rw [pow_succ, mul_comm]

theorem rank_large (r : ℕ) : (2:ℤ) ≤ 2^(r+1) := by
  have hp := (power r).pos
  rw [rank_step]
  omega

theorem locate_spec (c : Bool) (d : Dir) (h : u.length+i < r) :
    Face (time c (2^r)) (locate c r u d i) ∧ (locate c r u d i).Fits (region c (2^r)) := by
  induction r generalizing u c with
  | zero => omega
  | succ r ih =>
    cases u with
    | nil =>
      have hp := scale_bound (i := i) (m := r+1) (by simpa using h)
      rw [locate]
      exact ⟨part_face c d (power _) (power _) hp,
        (part_fits c d (power i).pos hp).trans (strip_fits c d (rank_large r))⟩
    | cons e u =>
      simp only [List.length_cons] at h
      obtain ⟨f,hm⟩ := ih false (u := u) (by omega)
      change Face (2*(2*2^r)) _ at f
      change Box.Fits _ (quarter (2*2^r)) at hm
      rw [← rank_step] at f hm
      rw [locate, Nat.add_sub_cancel]
      exact ⟨chart_face c e (power _) f hm, (chart_fits c _ e hm).trans (child_fits c e (rank_large r))⟩

theorem locate_strip {c : Bool} (d : Dir) (h : i < r) :
    (locate c r [] d i).Fits (strip c (2^r) d) := by
  rw [locate]
  exact part_fits c d (power i).pos (scale_bound h)

theorem locate_child {c : Bool} (e d : Dir) (h : u.length+i < r) :
    (locate c (r+1) (e::u) d i).Fits (child c (2^(r+1)) e) := by
  have hm := (locate_spec false d h).2
  change Box.Fits _ (quarter (2*2^r)) at hm
  rw [← rank_step] at hm
  rw [locate, Nat.add_sub_cancel]
  exact chart_fits c _ e hm

theorem tile_cover {c : Bool} (p : (region c (2^r)).Has x y) :
    ∃ (u : List Dir) (d : Dir) (i : ℕ), u.length+i < r ∧ (locate c r u d i).Has x y := by
  induction r generalizing c x y with
  | zero =>
    cases c <;> simp [region, whole, quarter, Box.Has] at p <;> omega
  | succ r ih =>
    rcases zone_cover p with ⟨d,h⟩ | ⟨e,h⟩
    · obtain ⟨a,b⟩ := strip_distance h
      obtain ⟨i,hi,hl,hr⟩ := choose_segment (r+1) a b
      exact ⟨[],d,i,by simpa using hi,(part_has h _).mpr ⟨hl,hr⟩⟩
    · rw [child, chart_has] at h
      have hh : (region false (2^r)).Has (backX c (2^(r+1)) e x y)
          (backY c (2^(r+1)) e x y) := by
        change (quarter (2*2^r)).Has _ _
        rwa [← rank_step]
      obtain ⟨u,d,i,hv,ht⟩ := ih hh
      refine ⟨e::u,d,i,by simp only [List.length_cons]; omega,?_⟩
      rw [locate, Nat.add_sub_cancel, chart_has]
      exact ht

end Sieve
