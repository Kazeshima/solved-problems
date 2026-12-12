import WernerHolevo.Selected

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {t : ℕ}

def Claimed (x : Spot t) := ∃ i, (chosen t i).1 = x ∨ (chosen t i).2 = x

theorem finite_claim {x : Spot t} (i : Z t)
    (h : (selected i).1 = x ∨ (selected i).2 = x) : Claimed x :=
  ⟨color i,by rwa [chosen_color]⟩

theorem short_claims (q : ℕ) (h : q < 2*t-1) :
    Claimed (t := t) (some (↑q), parity q) ∧
    Claimed (t := t) (some (↑q+1),parity q) := by
  let i : Z t := ↑q
  have hi : i.val=q := ZMod.val_natCast_of_lt (by omega)
  have he : selected i = ((some i,parity q),(some (i+1),parity q)) := by
    unfold selected
    rw [hi]
    split_ifs <;> first | rfl | omega
  exact ⟨finite_claim i (by rw [he]; exact Or.inl rfl),
    finite_claim i (by rw [he]; exact Or.inr rfl)⟩

theorem previous_claim (q : ℕ) (h : 0 < q) (hq : q ≤ 2*t-1) :
    Claimed (t := t) (some (↑q), !parity q) := by
  have he := (short_claims (t := t) (q-1) (by omega)).2
  have hu : parity (q-1) = !parity q := by
    have := parity_succ (q-1)
    rw [Nat.sub_add_cancel h] at this
    rw [this,Bool.not_not]
  rwa [hu, ← Nat.cast_one (R := Z t),← Nat.cast_add,Nat.sub_add_cancel h] at he

theorem special_claims (ht : 0 < t) :
    Claimed (t := t) (none,true) ∧ Claimed (t := t) (none,false) ∧
    Claimed (t := t) (some (↑(2*t-1)),true) ∧
    Claimed (t := t) (some (↑(2*t)),true) ∧
    Claimed (t := t) (some (↑(2*t)),false) ∧
    Claimed (t := t) (some (↑(2*t+1)),true) ∧
    Claimed (t := t) (some (↑(2*t+1)),false) ∧
    Claimed (t := t) (some (↑(2*t+2)),true) ∧
    Claimed (t := t) (some (↑(2*t+2)),false) ∧
    Claimed (t := t) (some 0,true) := by
  let a := (↑(2*t-1) : Z t)
  let b := (↑(2*t) : Z t)
  let c := (↑(2*t+1) : Z t)
  let d := (↑(2*t+2) : Z t)
  have ha : selected a = ((none,true),(some a,true)) := by
    have hv : a.val = 2*t-1 := ZMod.val_natCast_of_lt (by omega)
    rw [selected,hv]
    split_ifs <;> first | rfl | omega
  have hb : selected b = ((some b,true),(some c,true)) := by
    have hv : b.val = 2*t := ZMod.val_natCast_of_lt (by omega)
    have hc : b+1=c := by simp [b,c]
    rw [selected,hv,hc]
    split_ifs <;> first | rfl | omega
  have hc : selected c = ((some b,false),(some 0,true)) := by
    have hv : c.val = 2*t+1 := ZMod.val_natCast_of_lt (by omega)
    rw [selected,hv,if_pos rfl]
  have hd : selected d = ((none,false),(some d,false)) := by
    have hv : d.val = 2*t+2 := ZMod.val_natCast_of_lt (by omega)
    rw [selected,hv]
    split_ifs <;> first | rfl | omega
  exact ⟨finite_claim a (by rw [ha]; exact Or.inl rfl),
    finite_claim d (by rw [hd]; exact Or.inl rfl),
    finite_claim a (by rw [ha]; exact Or.inr rfl),
    finite_claim b (by rw [hb]; exact Or.inl rfl),
    finite_claim c (by rw [hc]; exact Or.inl rfl),
    finite_claim b (by rw [hb]; exact Or.inr rfl),
    ⟨none,Or.inl rfl⟩,⟨none,Or.inr rfl⟩,
    finite_claim d (by rw [hd]; exact Or.inr rfl),
    finite_claim c (by rw [hc]; exact Or.inr rfl)⟩

theorem all_claims (ht : 0 < t) : ∀ x : Spot t, Claimed x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀⟩ := special_claims ht
  rintro ⟨(_|x),u⟩
  · cases u <;> assumption
  let j := x.val
  have he : x = ↑j := (ZMod.natCast_zmod_val x).symm
  have hj : j < 2*t+3 := ZMod.val_lt _
  rw [he]
  by_cases hk : j=2*t+2
  · rw [hk]
    cases u <;> assumption
  by_cases hl : j=2*t+1
  · rw [hl]
    cases u <;> assumption
  by_cases hm : j=2*t
  · rw [hm]
    cases u <;> assumption
  by_cases hp : u = parity j
  · rw [hp]
    by_cases hn : j=2*t-1
    · have hq : parity j = true := by
        unfold parity
        exact decide_eq_true (by omega)
      rw [hq,hn]
      exact h₃
    exact (short_claims _ (by omega)).1
  rw [flip hp]
  by_cases hz : j=0
  · rw [hz,Nat.cast_zero]
    exact h₀
  exact previous_claim j (by omega) (by omega)

theorem plus_solution (ht : 0 < t) : Optimal (EndRound.V (Color t)) := by
  obtain ⟨e,he⟩ := prepared (rows (pivot ht)) (chosen t) (chosen_edge ht) (all_claims ht)
  obtain ⟨_,h⟩ := (even_schedule (pivot ht)).promote e he
  exact h.solve (by simp [Color,cardZ])

end Rounds

end WernerHolevo
