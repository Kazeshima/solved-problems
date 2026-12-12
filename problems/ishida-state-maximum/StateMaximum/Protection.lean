import StateMaximum.Counting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
A stable matching on selected proposers can certify a large grid of
histories. An unrestricted proposer never passes its assigned receiver.
This is the first-rejection argument, proved for every serial schedule.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e : Event n} {X : History n}
  {H : Finset (Agent n)} {c : Agent n → ℕ}

/-- One-based position in a strict list, even for scores with gaps. -/
def position (e : Event n) : ℕ :=
  (univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e)).card

variable {μ : Agent n → Agent n}

/-- Assigned proposers may offer through their assigned receiver.
Every other proposer has an individual numerical cap. -/
def Permitted (H : Finset (Agent n)) (μ : Agent n → Agent n) (c : Agent n → ℕ)
    (e : Event n) : Prop :=
  if e.1 ∈ H then I.ask e ≤ I.ask (e.1,μ e.1) else I.position e ≤ c e.1

/-- All permitted offers go to assigned receivers. At each such
receiver every permitted offer loses to, or is, its assigned offer. -/
def Protects (H : Finset (Agent n)) (μ : Agent n → Agent n) (c : Agent n → ℕ) : Prop :=
  ∀ p r, I.Permitted H μ c (p,r) →
    (∃ q ∈ H, μ q = r) ∧ (∀ q ∈ H, μ q = r → I.keep (p,r) ≤ I.keep (q,r))

variable {I}

theorem Reach.position_le (hx : I.Reach X) (he : e ∈ X) :
    I.position e ≤ pointers X e.1 := by
  let A := univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e)
  have hs : A.image (fun r => (e.1,r)) ⊆ X.filter (fun a => a.1 = e.1) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨?_,rfl⟩
    rcases (mem_filter.mp hr).2.lt_or_eq with h | h
    · exact (hx.previous he (e.1,r) ⟨rfl,h⟩).1
    · have heq : (e.1,r) = e := I.ask_inj (e := (e.1,r)) (f := e) rfl h
      rw [heq]
      exact he
  have hc := card_le_card hs
  rw [card_image_of_injOn (fun a _ b _ hab => congrArg Prod.snd hab)] at hc
  exact hc

/-- No assigned proposer can suffer a first rejection at its assigned
receiver. The proof does not assume that the final holders equal μ. -/
theorem Protects.permitted (hr : I.Protects H μ c)
    (hx : I.Reach X) (hb : Within H c X) (he : e ∈ X) : I.Permitted H μ c e := by
  induction hx generalizing e with
  | start => simp at he
  | @step X f old fresh can ih =>
    have sub : X ⊆ insert f X := subset_insert _ _
    have hb' : Within H c X :=
      fun p hp => le_trans (pointers_mono sub p) (hb p hp)
    rcases mem_insert.mp he with rfl | he
    · rw [Permitted]
      split
      · rename_i hp
        by_contra hn
        have hprev : I.Earlier (e.1,μ e.1) e := ⟨rfl,lt_of_not_ge hn⟩
        obtain ⟨g,hg,hge,hlt⟩ := (can _ hprev).2
        have hle := (hr g.1 g.2 (ih hb' hg)).2 e.1 hp hge.symm
        exact (not_lt_of_ge (show I.keep g ≤ I.keep (e.1,μ e.1) by
          change g.2 = μ e.1 at hge
          rw [← hge]
          exact hle)) hlt
      · rename_i hp
        have hnew := Reach.step old fresh can
        exact le_trans (hnew.position_le (mem_insert_self _ _)) (hb _ hp)
    · exact ih hb' he

theorem Protects.exists_grid (hr : I.Protects H μ c) :
    ∃ X, I.Reach X ∧ I.holders X = H ∧ ∀ p, p ∉ H → pointers X p = c p := by
  obtain ⟨X,hx⟩ := I.stopped_exists H c
  have hs : X.image Prod.snd ⊆ H.image μ := by
    intro r hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr (hr e.1 e.2 (hr.permitted hx.reach hx.bound he)).1
  have hh : H = I.holders X := by
    apply eq_of_subset_of_card_le hx.holds
    rw [hx.reach.holders_card]
    exact le_trans (card_le_card hs) card_image_le
  exact ⟨X,hx.reach,hh.symm,fun p hp => hx.filled (hh ▸ hp)⟩

theorem Protects.dimensions (hr : I.Protects H μ c) :
    ∀ p, p ∉ H → c p < I.trials (insert p H) p := by
  obtain ⟨X,hx,hh,hc⟩ := hr.exists_grid
  intro p hp
  rw [← hc p hp]
  exact hx.free_lt hh hp

/-- One certified holder class contributes an entire box. -/
theorem protects_lower (hr : I.Protects H μ c) :
    (∏ p ∈ univ \ H, (c p + 1)) ≤
      (I.states.filter (fun X => I.holders X = H)).card := by
  rw [I.holders_formula]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  exact fun p hp => hr.dimensions p (mem_sdiff.mp hp).2

theorem family_lower (I : Market n) (F : Finset (Finset (Agent n)))
    (weight : Finset (Agent n) → ℕ)
    (h : ∀ H ∈ F, ∃ (μ : Agent n → Agent n) (c : Agent n → ℕ),
      I.Protects H μ c ∧ weight H ≤ ∏ p ∈ univ \ H, (c p + 1)) :
    (∑ H ∈ F, weight H) ≤ I.states.card := by
  rw [I.count_formula]
  refine le_trans ?_ (sum_le_sum_of_subset
    (show F ⊆ (univ : Finset (Agent n)).powerset from
      fun _ _ => mem_powerset.mpr (subset_univ _)))
  apply sum_le_sum
  intro H hh
  obtain ⟨μ,c,hr,hw⟩ := h H hh
  rw [← I.holders_formula]
  exact le_trans hw (protects_lower hr)

end StableMatching.Market
