import StateMaximum.Reader
import StateMaximum.TraceTails

/-!
A permutation which has not been queried supplies uniform outside
positions. No independence between different positions of the same
permutation is used.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation.Reader
variable {κ α σ : Type} [DecidableEq α] [DecidableEq κ] [Fintype α] [Fintype κ]
  (R : Reader κ α σ)

theorem outsider (g : κ) (i : α) (t : ℕ)
    (hu : ∀ x, R.used x t g = ∅) :
    Upper univ (probe R.answer t (fun x => x g i)) (Fintype.card α) t := by
  let J := probe R.answer t (fun x => x g i)
  let swap := fun x : Supply κ α => fun r => twist x g (x g i) r
  have he : Redirects J t (fun _ => univ) swap := by
    intro x r _
    have hs : Seen R.answer t x (swap x r) := R.history_unchanged x g
      (by simp [hu]) (by simp [hu])
    have ha : swap x r g i = r := by simp [swap,twist]
    refine ⟨?_,?_,?_⟩
    · intro s hs'
      simp only [J,probe,if_neg hs'.ne,hs s hs']
    · simp [J,probe,ha]
    · change twist (swap x r) g (swap x r g i) (J x t) = x
      rw [ha,show J x t = x g i by simp [J,probe]]
      exact twist_back _ _ _ _
  exact he.upper (fun x => by simp)

end StateMaximum.Allocation.Reader
