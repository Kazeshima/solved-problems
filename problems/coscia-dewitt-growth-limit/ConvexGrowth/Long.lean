import Mathlib.Data.Finset.Card

/-! The crossing injection for reserved vertices in a rebuilt strip. -/
namespace ConvexGrowth
open Finset

abbrev Edges := Finset (ℕ × ℕ)

def cuts (E : Edges) (t : ℕ) :=
  E.filter (fun e => e.1 < t ∧ t ≤ e.2)

/-- The map p supplies a lower neighbor for each lower endpoint
in the strip. Only such endpoints need a uniqueness hypothesis. -/
def Protected (E R : Edges) (p : ℕ → ℕ) (q h : ℕ) :=
  (∀ e ∈ R, e ∈ E ∧ e.1 < h ∧ h ≤ e.2) ∧
  (∀ e ∈ R, q ≤ e.1 → p e.1 < q ∧ (p e.1,e.1) ∈ E) ∧
  ∀ e ∈ R, ∀ f ∈ R, q ≤ e.1 → e.1 = f.1 → e = f

def charge (p : ℕ → ℕ) (t : ℕ) (e : ℕ × ℕ) :=
  if e.1 < t then e else (p e.1,e.1)

variable {E R : Edges} {p : ℕ → ℕ} {q h t : ℕ}

theorem long_injection (hp : Protected E R p q h) (hl : q ≤ t) (hu : t ≤ h) :
    R.card ≤ (cuts E t).card := by
  refine card_le_card_of_injOn (charge p t) ?_ ?_
  · intro e he
    have hh := hp.1 e he
    apply mem_filter.mpr
    rw [charge]
    split
    · exact ⟨hh.1,by omega⟩
    · have hq := hp.2.1 e he (by omega)
      exact ⟨hq.2,by simp only; omega⟩
  · intro e he f hf h₀
    have hh := hp.1 e he
    have hk := hp.1 f hf
    unfold charge at h₀
    split_ifs at h₀
    · exact h₀
    · have := congrArg Prod.snd h₀
      simp only at this
      omega
    · have := congrArg Prod.snd h₀
      simp only at this
      omega
    · exact hp.2.2 e he f hf (by omega) (Prod.mk.inj h₀).2

theorem strip_cut (hp : Protected E R p q h) (hl : q ≤ t) (hu : t ≤ h)
    {E' : Edges} (hc : (cuts E' q).card ≤ R.card+2) :
    (cuts E' q).card ≤ (cuts E t).card+2 :=
  hc.trans (Nat.add_le_add_right (long_injection hp hl hu) 2)

theorem low_neighbor {u v w L k : ℕ}
    (hu : u < h) (hw : w+v ≤ 2*u+k) (hv : u+L+k ≤ v) : w < h-L := by omega

end ConvexGrowth
