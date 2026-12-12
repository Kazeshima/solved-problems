import NoGap.Unary
import NoGap.Terminal

/-!
# Equality at degrees one and two

The classification works for arbitrary alphabets and includes empty
sources. It eliminates degree two as a possible missing degree below
any realized larger positive degree.
-/

namespace Hughes.Gap
variable {α : Type} {u v w : List α} {n : Nat}

theorem Stalled.shape (h : Stalled u v) : Shape u v := by
  by_cases hu : u.length ≤ 1
  · exact Shape.short _ _ hu
  cases u with
  | nil => simp at hu
  | cons x u =>
    rw [List.length_cons] at hu
    obtain ⟨a,y,rfl⟩ := last_split u (by omega)
    have h' : Stalled ((x::a)++[y]) v := h
    obtain ⟨c,d,rfl⟩ := h'.ordered
    by_cases hxy : x = y
    · subst y
      rw [← run_add] at h' ⊢
      exact h'.unary
    by_cases hc : c = 0
    · subst c
      rw [run_zero,List.nil_append] at h' ⊢
      exact h'.unary
    by_cases hd : d = 0
    · subst d
      rw [run_zero,List.append_nil] at h' ⊢
      exact h'.unary
    change Shape ((x::a)++[y]) _
    rcases isolated_end h' hxy (by omega) (by omega) with ⟨i,hi,he⟩|⟨j,hj,he⟩
    · rw [he] at h' ⊢
      exact terminal_shape h' hxy hi (by omega) (by omega)
    · rw [he] at h' ⊢
      exact initial_shape h' hxy hj (by omega) (by omega)

theorem stalled_iff : Stalled u v ↔ Shape u v :=
  ⟨Stalled.shape,fun h w hw => h.all_one w (Weave.from_insert hw)⟩

theorem all_one_iff : AllOne u v ↔ Shape u v :=
  ⟨fun h => Stalled.shape (fun w hw => h w (Weave.from_insert hw)),Shape.all_one⟩

theorem stabilization : Stalled u v ↔ AllOne u v :=
  stalled_iff.trans all_one_iff.symm

def Attained (u v : List α) (n : Nat) := ∃ w, Exact n u v w

theorem one_attained (u v : List α) : Attained u v 1 := by
  refine ⟨u++v,by decide,?_,fun _ hj _ => hj⟩
  simpa using one [] v u

theorem two_iff : Attained u v 2 ↔ ¬ Shape u v := by
  constructor
  · rintro ⟨w,hw⟩ h
    have := hw.2.2 1 (by decide) (h.all_one _ (Weave.from_insert hw.2.1))
    omega
  · intro hn
    apply Classical.byContradiction
    intro ht
    apply hn
    apply Stalled.shape
    intro w hw
    apply Classical.byContradiction
    exact fun hh => ht ⟨w,exact_two hw hh⟩

theorem no_gap_two (h : Attained u v n) (hn : 1 < n) : Attained u v 2 := by
  obtain ⟨w,hw⟩ := h
  apply two_iff.mpr
  intro hs
  have := hw.2.2 1 (by decide) (hs.all_one _ (Weave.from_insert hw.2.1))
  omega

theorem through_three (h : Attained u v n) (hn : n ≤ 3) :
    ∀ k, 0 < k → k ≤ n → Attained u v k := by
  intro k hk hk'
  by_cases h₁ : k = 1
  · subst k
    exact one_attained _ _
  by_cases h₂ : k = n
  · exact h₂.symm ▸ h
  have : k = 2 := by omega
  subst k
  exact no_gap_two h (by omega)

end Hughes.Gap
