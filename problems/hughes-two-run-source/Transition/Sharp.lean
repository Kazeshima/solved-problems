import Transition.Score

/-!
# Sharpness of the estimate

When the unrestricted word uses only a third letter, both the score
and the actual maximum have simple formulas. Both endpoints of the
one-unit estimate occur for arbitrarily large scores.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool} [DecidableEq α]

theorem third_score (side : Bool) (hx : x≠z) (hy : y≠z)
    (hp : 0<p) (hq : 0<q) (hn : 2≤n) :
    score side x y p q (run z n) = min (p+q+fee side) (n-fee side) := by
  let m := score side x y p q (run z n)
  let d := fee side
  let k := min (p+q+d) (n-d)
  have hd : d≤1 := fee_le side
  have hm : 1≤m := Nat.le_max_left _ _
  apply Nat.le_antisymm
  · change m≤k
    by_cases h : 2≤m
    · have h₀ : Room side x y p q (run z n) m := (le_score h).mp (Nat.le_refl _)
      rcases h₀ with ⟨L,R,hLR,_,_,ht⟩|⟨hc,ht⟩|⟨hc,ht⟩
      · obtain ⟨hl,hr,he⟩ := split_run hLR.symm
        rw [hl,hr,other_const hx.symm,other_const hy.symm] at ht
        unfold k d at *
        omega
      · rw [other_const hy.symm] at ht
        unfold k d at *
        omega
      · rw [run_reverse,other_const hx.symm] at ht
        unfold k d at *
        omega
    unfold k
    omega
  · change k≤m
    by_cases h : 2≤k
    · apply (le_score h).mpr
      let i := min (n-1) (p+d)
      refine Or.inl ⟨run z i,run z (n-i),?_,?_,?_,?_⟩
      · rw [←run_add, Nat.add_sub_of_le (by unfold i; omega)]
      · rw [other_const hx.symm]
        unfold i
        omega
      · rw [other_const hy.symm]
        unfold i
        omega
      · rw [other_const hx.symm,other_const hy.symm]
        change k+d ≤ min (p+d) i + min (q+d) (n-i)
        unfold k i
        omega
    omega

theorem third_maximum (side : Bool) (hx : x≠z) (hy : y≠z)
    (hp : 0<p) (hq : 0<q) (hn : 2≤n) :
    let j := min (p+q+fee side) (n+1-fee side)
    Degree side x y p q (run z n) j ∧
      ∀ k, Degree side x y p q (run z n) k → k≤j := by
  let U := run x p++run y q
  have ht : other z U=p+q := by simp [U,other_const hx,other_const hy]
  have hl : U.length=p+q := by simp [U]
  cases side with
  | false =>
    let j := min (p+q) (n+1)
    change Attained U (run z n) j ∧ ∀ k, Attained U (run z n) k → k≤j
    constructor
    · obtain ⟨W,hW⟩ := free_first z U (by unfold j; omega : j-1≤n) (by unfold j; omega)
      obtain ⟨i,hi,_,he⟩ := hW.expansion.dual_slots
      refine ⟨W,exact_by_masks he (by unfold j; omega) (by unfold j at *; omega) ?_⟩
      intro m h₁ h₂ h₃
      have hh := hW.lower (m:=m) (n:=[]) (t:=0) (by simpa using h₃) h₁
        (fun u hu => run_mem (h₂ ▸ hu)) (Or.inl rfl)
      simp at hh
      omega
    · rintro k ⟨W,hW⟩
      have he := Weave.from_insert hW.2.1
      have hg := exact_cap hW (by_letters he)
      obtain ⟨d,hd⟩ := he.swap.expand
      obtain ⟨i,hi,_,ha⟩ := hd.dual_slots
      have hb := hd.bounds
      have hc := exact_cap hW ha
      unfold j
      omega
  | true =>
    let j := min (p+q+1) n
    change Attained (run z n) U j ∧ ∀ k, Attained (run z n) U k → k≤j
    constructor
    · obtain ⟨W,hW⟩ := expand_any z U (by unfold j; omega : j-1 ≤ n-1)
        (by unfold j; omega)
      have hh : U.getLast?≠some z := by
        cases q with
        | zero => omega
        | succ q => simp [U,run_end,hy]
      refine ⟨W++[z],?_⟩
      have hg := hW.forced_exact (y:=z) (Or.inl hh)
      rw [←run_end,show n-1+1=n by omega,show j-1+1=j by unfold j; omega] at hg
      exact hg
    · rintro k ⟨W,hW⟩
      have he := Weave.from_insert hW.2.1
      have hg := exact_cap hW (by_letters he)
      obtain ⟨d,hd⟩ := he.expand
      have hb := hd.bounds
      have hc := exact_cap hW (by simpa using hd.bundle [] : Insert (d+1) (run z n) U W)
      rw [run_len] at hg
      unfold j
      omega

end Hughes.Gap.Transition
