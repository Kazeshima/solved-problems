import WernerHolevo.Far

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {t : ℕ}

abbrev Choice (t : ℕ) := Z t → Option (Fin t)

def rows (f : Choice t) : Color t → Route (Spot t)
  | none => farRow t
  | some c => useRow (c-half t) (f (c-half t))

def color (i : Z t) := some (i+half t)

theorem fits (f : Choice t) (i : Z t) : Fits i (rows f (color i)) := by
  simp only [rows,color,add_sub_cancel_right]
  exact useRow_fits _ _

theorem flip {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

theorem rows_center (f : Choice t) (y : Z t) (u v : Bool) :
    ∃ c, (rows f c).edge (none,u) (some y,v) := by
  by_cases h : u=v
  · subst u
    exact ⟨color y,(fits f y).main _ _ (hex_third _ _ _ v)⟩
  refine ⟨color (y-1),(fits f (y-1)).main _ _ ?_⟩
  have hh := hex_second (some (y-1)) (some (y-1+1)) (none : Color t) v
  rw [flip h]
  simpa only [six,sub_add_cancel] using hh

theorem rows_adjacent (f : Choice t) (i : Z t) (u v : Bool) :
    ∃ c, (rows f c).edge (some i,u) (some (i+1),v) := by
  by_cases h : v=u
  · subst v
    exact ⟨color i,(fits f i).main _ _ (hex_first _ _ _ u)⟩
  rw [flip h]
  exact ⟨none,far_edge _ _⟩

theorem rows_finite (f : Choice t) (x y : Z t) (h : x ≠ y) (u v : Bool) :
    ∃ c, (rows f c).link (some x,u) (some y,v) := by
  let i := half t * (x+y) - half t
  have he : x+y = (rowEven i).center + (rowEven i).center := by
    change x+y = (i+half t) + (i+half t)
    dsimp [i]
    rw [sub_add_cancel,halved]
  rcases (rowEven i).fibres he h with (⟨h₁,h₂⟩|⟨h₁,h₂⟩)|⟨j,hj⟩
  · obtain ⟨c,hc⟩ := rows_adjacent f i u v
    rw [h₁,h₂]
    exact ⟨c,Or.inl hc⟩
  · obtain ⟨c,hc⟩ := rows_adjacent f i v u
    rw [h₁,h₂]
    exact ⟨c,Or.inr hc⟩
  refine ⟨color i,Or.inl ((fits f i).other j _ _ (square_hits ?_ u v))⟩
  simpa [Same] using hj

theorem even_schedule (f : Choice t) : Schedule (rows f) where
  full c := by
    cases c with
    | none => exact far_full _
    | some c => exact (useRow_fits _ _).full
  hole c b := by
    cases c with
    | none => rfl
    | some c =>
      simp only [rows]
      rw [(useRow_fits _ _).hole, sub_add_cancel]
  all := by
    rintro ⟨(_|x),u⟩ ⟨(_|y),v⟩ h
    · exact (h rfl).elim
    · obtain ⟨c,hc⟩ := rows_center f y u v
      exact ⟨c,Or.inl hc⟩
    · obtain ⟨c,hc⟩ := rows_center f x v u
      exact ⟨c,Or.inr hc⟩
    exact rows_finite f x y (fun he => h (congrArg some he)) u v

theorem even_solution (t : ℕ) : Optimal (Sites (Points (Color t))) :=
  (even_schedule (t := t) (fun _ => none)).solve

end Rounds

end WernerHolevo
