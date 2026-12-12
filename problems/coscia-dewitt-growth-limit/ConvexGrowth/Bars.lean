import ConvexGrowth.Deficit
import Mathlib.Data.List.Sublists

/-! Stars and bars, applied to all the nonexceptional deficits together. -/
namespace ConvexGrowth
open List

def bars : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, x::t => (a+x) :: bars (a+x+1) t

variable {a b k n s : ℕ} {p q : List ℕ}

theorem bars_length (a : ℕ) (p : List ℕ) : (bars a p).length = p.length := by
  induction p generalizing a with
  | nil => rfl
  | cons x t ih => simp only [bars,length_cons,ih]

theorem bars_inj (h : bars a p = bars a q) : p = q := by
  induction p generalizing a q with
  | nil => cases q <;> simp [bars] at *
  | cons x t ih =>
    cases q with
    | nil => simp [bars] at h
    | cons y q =>
      obtain ⟨hl,hr⟩ := cons.inj h
      have : x = y := by omega
      subst y
      rw [ih hr]

theorem bars_sub (a : ℕ) (h : p.sum + p.length ≤ n) :
    bars a p <+ range' a n := by
  induction p generalizing a n with
  | nil => simp [bars]
  | cons x p ih =>
    rw [sum_cons,length_cons] at h
    rw [bars,show n = x + ((n-x-1)+1) by omega,← range'_append_1,range'_succ]
    exact (Sublist.cons₂ _ (ih _ (by omega))).trans (sublist_append_right _ _)

theorem loss_codes (S : Finset (List ℕ)) (hs : ∀ p ∈ S, p.sum ≤ s)
    (hn : ∀ p ∈ S, p.length = n) : S.card ≤ (s+n).choose n := by
  have hh : S.card ≤ ((range (s+n)).sublistsLen n).toFinset.card := by
    refine Finset.card_le_card_of_injOn (bars 0) ?_ (fun _ _ _ _ he => bars_inj he)
    intro p hp
    simp only [mem_toFinset,mem_sublistsLen,bars_length,hn p hp]
    rw [range_eq_range']
    exact ⟨bars_sub _ (Nat.add_le_add (hs _ hp) (hn _ hp).le),trivial⟩
  apply hh.trans
  simpa only [length_sublistsLen,length_range] using
    toFinset_card_le ((range (s+n)).sublistsLen n)

theorem excursion_codes (S : Finset (List ℕ))
    (hk : ∀ p ∈ S, LocalConvex.Good k (a::b::p))
    (hs : ∀ p ∈ S, (deficits k a b p).sum ≤ s)
    (hn : ∀ p ∈ S, p.length = n) : S.card ≤ (s+n).choose n := by
  have hu : Set.InjOn (deficits k a b) S := by
    intro p hp q hq he
    rw [← restore_deficits (hk p hp),he,restore_deficits (hk q hq)]
  rw [← Finset.card_image_of_injOn hu]
  apply loss_codes
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    exact hs p hp
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    exact (deficits_length _ _ _ p).trans (hn p hp)

end ConvexGrowth
