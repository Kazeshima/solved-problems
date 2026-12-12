import ConvexGrowth.Width

/-! Reachability of the adjusted marker from an excursion. When
testing a cut at or above the threshold, it suffices to inspect each
excursion through its outgoing edge to a low neighbor. We use zero
as the final destination without changing the side of this edge. -/
namespace ConvexGrowth
open List

def below (t : ℕ) (p : List ℕ) := p.all (fun x => decide (x < t))

def excursionWidth (t : ℕ) (E : List (List ℕ)) :=
  (E.map (walk (cross t) 0)).sum

variable {h t M d : ℕ} {p : List ℕ} {E : List (List ℕ)}

theorem zero_walk_below (ht : 0 < t) (h : walk (cross t) 0 p = 0) : below t p = true := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [walk] at h
    have hh := ih (by omega)
    have h₀ : p.headD 0 < t := by
      cases p with
      | nil => exact ht
      | cons a p => exact of_decide_eq_true (all_eq_true.mp hh a (by simp))
    have hx : x < t := by
      unfold cross up down at h
      split_ifs at h <;> omega
    simpa [below,hx] using hh

theorem near_count (ht : 0 < t) (E : List (List ℕ)) :
    E.length ≤ (E.filter (below t)).length + excursionWidth t E := by
  induction E with
  | nil => simp
  | cons p E ih =>
    unfold excursionWidth at ih ⊢
    rw [length_cons,filter_cons,map_cons,sum_cons]
    split
    · rw [length_cons]
      omega
    · have h : walk (cross t) 0 p ≠ 0 := by
        intro he
        exact (by assumption : ¬ below t p = true) (zero_walk_below ht he)
      omega

theorem short_flatten (hd : ∀ p ∈ E, d ≤ p.length) :
    E.length*d ≤ E.flatten.length := by
  induction E with
  | nil => simp
  | cons p E ih =>
    have hp := hd p (by simp)
    have hh := ih (by intro q hq; exact hd q (by simp [hq]))
    rw [length_cons,Nat.succ_mul,flatten_cons,length_append]
    omega

theorem filter_flatten_sub (f : List ℕ → Bool) (E : List (List ℕ)) :
    (E.filter f).flatten <+ E.flatten := by
  induction E with
  | nil => simp
  | cons p E ih =>
    rw [filter_cons,flatten_cons]
    split
    · rw [flatten_cons]
      exact ih.append_left _
    exact ih.trans (sublist_append_right _ _)

theorem short_near (hd : ∀ p ∈ E, d ≤ p.length)
    (hu : E.flatten.Nodup) (hh : ∀ x ∈ E.flatten, h ≤ x) (t : ℕ) :
    (E.filter (below t)).length*d ≤ t-h := by
  have he : (E.filter (below t)).flatten ⊆ range' h (t-h) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_flatten.mp hx
    obtain ⟨hl,hr⟩ := mem_filter.mp hp
    have hs := hh x (mem_flatten.mpr ⟨p,hl,hx⟩)
    have ht : x < t := of_decide_eq_true (all_eq_true.mp hr x hx)
    exact mem_range'.mpr ⟨x-h,by omega,by omega⟩
  have hu' := hu.sublist (filter_flatten_sub (below t) E)
  have := (hu'.subperm he).length_le
  rw [length_range'] at this
  exact le_trans (short_flatten (fun p hp => hd p (mem_filter.mp hp).1)) this

end ConvexGrowth
