import StateMaximum.Redirect
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
Expose independent uniform permutations in an adaptive order. The
request at time t may depend on every earlier answer. Swapping the
current answer with a previously unused value in this permutation
leaves the entire past unchanged.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

abbrev Supply (κ α : Type) := κ → Equiv.Perm α

structure Reader (κ α σ : Type) where
  start : σ
  request : ℕ → σ → κ × α
  advance : ℕ → σ → α → σ

namespace Reader
variable {κ α σ : Type} (R : Reader κ α σ)

def state (x : Supply κ α) : ℕ → σ
  | 0 => R.start
  | t+1 =>
    let z := state x t
    let q := R.request t z
    R.advance t z (x q.1 q.2)

def query (x : Supply κ α) (t : ℕ) := R.request t (R.state x t)
def answer (x : Supply κ α) (t : ℕ) := x (R.query x t).1 (R.query x t).2

theorem state_next (x : Supply κ α) (t : ℕ) :
    R.state x (t+1) = R.advance t (R.state x t) (R.answer x t) := rfl

theorem state_agree {x y : Supply κ α} {t : ℕ} (h : Seen R.answer t x y) :
    R.state x t = R.state y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state_next,state_next,ih (fun s hs => h s (by omega)),h t (by omega)]

theorem query_agree {x y : Supply κ α} {t : ℕ} (h : Seen R.answer t x y) :
    R.query x t = R.query y t := by rw [query,query,R.state_agree h]

variable [DecidableEq α] [DecidableEq κ]

def used (x : Supply κ α) (t : ℕ) (g : κ) :=
  ((range t).filter (fun s => (R.query x s).1 = g)).image (R.answer x)

def twist (x : Supply κ α) (g : κ) (r s : α) : Supply κ α :=
  Function.update x g ((x g).trans (Equiv.swap r s))

theorem twist_back (x : Supply κ α) (g : κ) (r s : α) :
    twist (twist x g r s) g s r = x := by
  funext k
  ext i
  by_cases hk : k = g
  · subst k
    simp [twist,Equiv.swap_comm s r]
  · simp [twist,Function.update_of_ne hk]

theorem history_unchanged (x : Supply κ α) (g : κ) {r s : α} {t : ℕ}
    (hr : r ∉ R.used x t g) (hs : s ∉ R.used x t g) :
    Seen R.answer t x (twist x g r s) := by
  induction t with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    have sub : R.used x t g ⊆ R.used x (t+1) g := by
      exact image_subset_image (filter_subset_filter _ (range_mono (Nat.le_succ _)))
    have old := ih (fun h => hr (sub h)) (fun h => hs (sub h))
    intro j hj
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · exact old j h
    rw [answer,answer,← R.query_agree old]
    by_cases he : (R.query x j).1 = g
    · have hm : R.answer x j ∈ R.used x (j+1) g :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),he⟩)
      have hn : R.answer x j ≠ r := fun hv => hr (hv ▸ hm)
      have hp : R.answer x j ≠ s := fun hv => hs (hv ▸ hm)
      rw [he,twist,Function.update_self,Equiv.trans_apply]
      unfold answer at hn hp
      rw [he] at hn hp
      rw [Equiv.swap_apply_of_ne_of_ne hn hp]
    · rw [twist,Function.update_of_ne he]

def redirect (x : Supply κ α) (t : ℕ) (s : α) :=
  twist x (R.query x t).1 (R.answer x t) s

variable [Fintype α]

def available (x : Supply κ α) (t : ℕ) := univ \ R.used x t (R.query x t).1

theorem redirect_law (t : ℕ)
    (fresh : ∀ x, R.answer x t ∉ R.used x t (R.query x t).1) :
    Redirects R.answer t (fun x => R.available x t) (fun x => R.redirect x t) := by
  intro x r hr
  let y := R.redirect x t r
  have he : Seen R.answer t x y := R.history_unchanged _ _ (fresh x) (mem_sdiff.mp hr).2
  have hq := R.query_agree he
  have ha : R.answer y t = r := by
    rw [answer,← hq]
    unfold y redirect twist
    rw [Function.update_self,Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _
  refine ⟨he,ha,?_⟩
  change twist y (R.query y t).1 (R.answer y t) (R.answer x t) = x
  rw [← hq,ha]
  exact twist_back _ _ _ _

theorem unseen_available (x : Supply κ α) (t : ℕ) :
    unseen (R.answer x) t ⊆ R.available x t := by
  intro r hr
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hu
  obtain ⟨s,hs,he⟩ := mem_image.mp hu
  have hu : ∀ s < t, R.answer x s ≠ r := by simpa [unseen] using hr
  exact hu _ (mem_range.mp (mem_filter.mp hs).1) he

variable [Fintype κ]

theorem law {t l : ℕ}
    (fresh : ∀ x, R.answer x t ∉ R.used x t (R.query x t).1)
    (cap : ∀ x, (R.used x t (R.query x t).1).card ≤ l) :
    Upper univ R.answer (Fintype.card α - l) t ∧ Lower univ R.answer (Fintype.card α) t := by
  have he := R.redirect_law t fresh
  refine ⟨he.upper ?_,he.lower (fun w => R.unseen_available w t)⟩
  intro w
  rw [available,card_sdiff (subset_univ _),card_univ]
  exact Nat.sub_le_sub_left (cap w) _

end Reader
end StateMaximum.Allocation
