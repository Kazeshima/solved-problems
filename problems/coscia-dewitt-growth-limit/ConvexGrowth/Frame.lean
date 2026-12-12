import ConvexGrowth.Seam
import Mathlib.Data.Finset.Prod

/-! A complete framed permutation has fixed first and last pairs. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List
open scoped Classical
noncomputable section

def framed (k n : ℕ) := (LocalConvex.permutations k n).filter
    (fun p => 2 ≤ n ∧ (∃ t, p = 0::1::t) ∧ (∃ t, p = t++[n-2,n-1]))

def frameCount (k n : ℕ) := (framed k n).card

variable {p q : List ℕ} {k m n : ℕ}

theorem mem_framed : p ∈ framed k n ↔ IsPerm k n p ∧ 2 ≤ n ∧
    (∃ t, p = 0::1::t) ∧ (∃ t, p = t++[n-2,n-1]) := by
  simp only [framed,Finset.mem_filter,LocalConvex.mem_permutations]

theorem frame_le (k n : ℕ) : frameCount k n ≤ LocalConvex.count k n :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem good_range (k a n : ℕ) : Good k (range' a n) := by
  induction n generalizing a with
  | zero => exact good_short (by simp)
  | succ n ih =>
    rw [range'_succ]
    cases n with
    | zero => exact good_short (by simp)
    | succ n =>
      cases n with
      | zero => exact good_short (by simp)
      | succ n =>
        have hh := ih (a+1)
        rw [range'_succ,range'_succ] at hh ⊢
        exact good_cons.mpr ⟨by omega,hh⟩

theorem frame_pos (k : ℕ) (hn : 2 ≤ n) : 1 ≤ frameCount k n := by
  apply Finset.card_pos.mpr
  refine ⟨range n,mem_framed.mpr ⟨⟨Perm.refl _,?_⟩,hn,?_,?_⟩⟩
  · rw [range_eq_range']
    exact good_range _ _ _
  · obtain ⟨l,rfl⟩ : ∃ l, n=l+2 := ⟨n-2,by omega⟩
    exact ⟨range' 2 l,by rw [range_eq_range',range'_succ,range'_succ]⟩
  · obtain ⟨l,rfl⟩ : ∃ l, n=l+2 := ⟨n-2,by omega⟩
    exact ⟨range l,by simp [range_succ]⟩

theorem frame_splice (hp : p ∈ framed k m) (hq : q ∈ framed k n) :
    p ++ shift m q ∈ framed k (m+n) := by
  obtain ⟨h₁,hm,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_framed.mp hp
  obtain ⟨h₂,hn,⟨c,hc⟩,⟨d,hd⟩⟩ := mem_framed.mp hq
  apply mem_framed.mpr
  refine ⟨⟨?_,?_⟩,by omega,⟨a++shift m q,by rw [ha]; rfl⟩,⟨p++shift m d,?_⟩⟩
  · rw [range_eq_range',← range'_append_1,Nat.zero_add,← range_eq_range']
    exact h₁.1.append (shift_perm m h₂.1)
  · have hh := (shift_good m k q).mpr h₂.2
    rw [hb,hc,shift_cons,shift_cons,Nat.add_zero, List.append_assoc,cons_append,
      cons_append,nil_append]
    rw [hc,shift_cons,shift_cons,Nat.add_zero] at hh
    exact seam.mpr ⟨hb ▸ h₁.2,good_cons.mpr ⟨by omega,good_cons.mpr ⟨by omega,hh⟩⟩⟩
  · rw [hd]
    simp [shift,show m+n-2=m+(n-2) by omega,show m+n-1=m+(n-1) by omega]

theorem frame_mul (k m n : ℕ) :
    frameCount k m * frameCount k n ≤ frameCount k (m+n) := by
  unfold frameCount
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => t.1 ++ shift m t.2)
  · rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    exact frame_splice hp hq
  · rintro ⟨p,q⟩ ht ⟨u,v⟩ ht' he
    have hl := (mem_framed.mp (Finset.mem_product.mp ht).1).1.length
    have hr := (mem_framed.mp (Finset.mem_product.mp ht').1).1.length
    have hlen : p.length=u.length := hl.trans hr.symm
    exact Prod.ext (append_inj_left he hlen) (shift_inj (append_inj_right he hlen))

end
end ConvexGrowth
