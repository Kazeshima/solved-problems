import NextMoment.Moments

/-! Strict moment comparison, including the quantitative margin and the unobstructed case. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

theorem First.lower_bound (h : G.First A d) :
    2 * G.totalMass P A (d+1) + 2 * G.totalMargin P A d ≤
      4^(d+1) * (G.q P A (d+1) - G.base.q P A (d+1)) := by
  rw [h.next_exact P]
  exact add_le_add_left (h.gap P) _

theorem First.strict (h : G.First A d) :
    G.base.q P A d < G.q P A d ∧ G.base.q P A (d+1) < G.q P A (d+1) := by
  constructor
  · have hh : 0 < 4^d * (G.q P A d - G.base.q P A d) := by
      rw [h.leading_exact P]
      exact mul_pos (by norm_num) (h.total_pos P)
    exact sub_pos.mp (pos_of_mul_pos_right hh (by positivity))
  · have hh := lt_of_lt_of_le
      (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (G.totalMass_nonneg P A (d+1)))
        (mul_pos (by norm_num) (h.margin_pos P))) (h.lower_bound P)
    exact sub_pos.mp (pos_of_mul_pos_right hh (by positivity))

theorem First.through (h : G.First A d) {k : ℕ} (hk : k ≤ d+1) :
    G.base.q P A k ≤ G.q P A k := by
  rcases Nat.lt_trichotomy k d with h'|rfl|h'
  · exact (h.equal P k h').ge
  · exact (h.strict P).1.le
  · rw [show k = d+1 by omega]
    exact (h.strict P).2.le

theorem no_obstruction (G : Cover V E I) (P : Parameters E) (A : Finset E)
    (h : ∀ U D, ¬ G.Failed U D) : G.q P A = G.base.q P A := by
  funext k
  cases k with
  | zero => simp
  | succ k =>
    have hv : X^(k+1) ∣ G.diagonal P A k := by
      rw [X_pow_dvd_iff]
      intro n hn
      rw [diagonal,uniform_sum]
      apply sum_eq_zero
      intro m hm
      exact response_vanish P A ((mem_filter.mp hm).2.le.trans (Nat.le_of_lt_succ hn)) (h _)
    have he := G.q_scaled P A (le_refl k)
    rw [readout_zero hv,mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

variable [Fintype E]

theorem exists_first {U D} (h : G.Failed U D) : ∃ d, G.First univ d := by
  classical
  let pred (d : ℕ) := ∃ S : Finset V, S.card = d ∧ ∃ L, G.Failed S L
  have hex : ∃ d, pred d := ⟨U.card,U,rfl,D,h⟩
  let d := Nat.find hex
  obtain ⟨W,hw,L,hl⟩ := Nat.find_spec hex
  refine ⟨d,fun S hs B hh => ?_,W,hw,L,(mem_family _).mpr ⟨subset_univ _,hl⟩⟩
  exact Nat.find_min hex hs ⟨S,rfl,B,hh⟩

theorem dichotomy (G : Cover V E I) (P : Parameters E) :
    G.q P univ = G.base.q P univ ∨
    ∃ d, G.First univ d ∧ 2 ≤ d ∧ d ≤ Fintype.card V ∧
      (∀ k < d, G.q P univ k = G.base.q P univ k) ∧
      G.base.q P univ d < G.q P univ d ∧
      G.base.q P univ (d+1) < G.q P univ (d+1) := by
  by_cases hn : ∀ U D, ¬ G.Failed U D
  · exact Or.inl (G.no_obstruction P univ hn)
  · push_neg at hn
    obtain ⟨U,D,h⟩ := hn
    obtain ⟨d,hd⟩ := exists_first h
    obtain ⟨W,hw,_⟩ := hd.witness
    exact Or.inr ⟨d,hd,hd.two,hw ▸ card_le_univ W,hd.equal P,hd.strict P⟩

theorem connected_equal_iff (G : Cover V E I) (P : Parameters E)
    (hc : G.Conn univ univ) :
    G.q P univ = G.base.q P univ ↔ ∃ f, G.Section univ f := by
  constructor
  · intro he
    by_contra! h
    obtain ⟨d,hd⟩ := exists_first (show G.Failed univ univ from
      ⟨mem_univ _,fun _ _ => ⟨mem_univ _,mem_univ _⟩,hc,h⟩)
    exact (hd.strict P).1.ne (congrFun he.symm d)
  · rintro ⟨f,hf⟩
    exact G.no_obstruction P _ (fun _ _ h => h.clash f (hf.mono (subset_univ _)))

end Cover
end
end NextMoment
