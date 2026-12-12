import StateMaximum.TraceCoupling
import StateMaximum.SampleLaw
import StateMaximum.CouponCriterion
import StateMaximum.OverflowCriterion
import StateMaximum.LossCriterion

/-!
Numerical hypotheses independent of the preference profile. Under
them, for every fixed h-set of proposers, at least a quarter of the
permutation supplies give a large protected grid on this holder set.
-/

open Finset StableMatching StableMatching.Market StateMaximum.Allocation
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock

structure Regime (h b m t T w : ℕ) where
  positive : 0 < h
  cap : b + m ≤ h
  horizon : t ≤ T
  a : ℝ
  u : ℝ
  scales : Scales (Fin h) b T a u
  coupon : CouponOK h b t T
  i : ℕ
  K : ℕ
  endLevel : i + K = h-b
  B : ℕ → ℕ
  overflow : OverflowOK (den (Fin h)) b T i K B a u
  cost : LossOK (den (Fin h)) h t m w a u

variable {n h b m t T w : ℕ}

def Good (hn : h ≤ n) (H : Finset (Agent n)) (b m w : ℕ) (x : Cases n h T) :=
  ∃ X Y, (base x).Filled b H (block hn) X ∧ Y ⊆ X ∧
    ∑ p ∈ univ \ H, (base x).loss b m Y p ≤ (n-h)*w

private theorem four_bad {α : Type} {S A B C D G : Finset α}
    (h1 : 8*A.card ≤ S.card) (h2 : 8*B.card ≤ S.card)
    (h3 : 4*C.card ≤ S.card) (h4 : 4*D.card ≤ S.card)
    (hu : ∀ x ∈ S, x ∉ A → x ∉ B → x ∉ C → x ∉ D → x ∈ G) :
    S.card ≤ 4 * G.card := by
  have hs : S ⊆ A ∪ (B ∪ (C ∪ (D ∪ G))) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact mem_union_left _ ha
    apply mem_union_right
    by_cases hb : x ∈ B
    · exact mem_union_left _ hb
    apply mem_union_right
    by_cases hc : x ∈ C
    · exact mem_union_left _ hc
    apply mem_union_right
    by_cases hd : x ∈ D
    · exact mem_union_left _ hd
    exact mem_union_right _ (hu x hx ha hb hc hd)
  have := card_le_card hs
  have ha := card_union_le A (B ∪ (C ∪ (D ∪ G)))
  have hb := card_union_le B (C ∪ (D ∪ G))
  have hc := card_union_le C (D ∪ G)
  have hd := card_union_le D G
  omega

namespace Plan
variable (A : Plan n h b T)

def probeRow (p : Agent n) (x : Cases n h T) (i : ℕ) : Fin h :=
  if hi : b+i < h then rows x p ⟨b+i,hi⟩ else ⟨0,A.hh⟩

theorem probe_uniform (hc : b+m ≤ h) :
    ∀ p ∈ univ \ A.team, ∀ i < m,
      Upper univ (probe A.draw t (fun x => A.probeRow p x i)) h t := by
  intro p hp i hi
  have hb : b+i < h := by omega
  simp only [probeRow,dif_pos hb]
  exact A.outside_law (mem_sdiff.mp hp).2 ⟨_,hb⟩ _

theorem coupled_loss (x : Cases n h T) (hs : A.Synced x t)
    (hc : b+m ≤ h) (p : Agent n) :
    (base x).loss b m (A.log x t) p = lossTest (A.draw x) (A.probeRow p x) t m := by
  refine sum_congr rfl ?_
  intro i hi
  have hu := mem_range.mp hi
  have hb : b+i < h := by omega
  have ht : (base x).target (b+i) p = site A.hn (rows x p ⟨b+i,hb⟩) :=
    site_target A.hn (rows x) p ⟨b+i,hb⟩
  simp only [ht,hs.2.2.1,probeRow,dif_pos hb]

theorem many_good (reg : Regime h b m t T w) :
    Fintype.card (Cases n h T) ≤
      4 * (univ.filter (Good (T := T) A.hn A.team b m w)).card := by
  let Ω := (univ : Finset (Cases n h T))
  have hb0 : b ≤ h := by have := reg.cap; omega
  have hu : ∀ s < T, Upper Ω A.draw b s := fun s hs => (A.law hb0 hs).1
  have hl : ∀ s < T, Lower Ω A.draw h s := fun s hs => (A.law hb0 hs).2
  obtain ⟨h1,h2⟩ := coupon_tails (Fintype.card_fin h) A.hh reg.horizon hu hl reg.coupon
  have h3 := overflow_tail reg.scales hu reg.overflow
  rw [show reg.i+1+reg.K = h-b+1 by have := reg.endLevel; omega] at h3
  have h4 := loss_tail reg.scales hu reg.horizon A.hh reg.cost
    (univ \ A.team) A.probeRow (A.probe_uniform reg.cap)
  rw [← card_univ]
  apply four_bad h1 h2 h3 h4
  intro x hx ha hbFail hc hd
  have ha' : 0 < missing (A.draw x) t := Nat.pos_of_ne_zero
    (fun h => ha (mem_filter.mpr ⟨hx,h⟩))
  have hb' : missing (A.draw x) T = 0 := Nat.eq_zero_of_not_pos
    (fun h => hbFail (mem_filter.mpr ⟨hx,h⟩))
  have hc' : offers (A.draw x) (h-b+1) T = 0 := by
    by_contra hn
    exact hc (mem_filter.mpr ⟨hx,hn⟩)
  have hs := (A.coupled x reg.horizon hc').resolve_left (A.not_filled x ha')
  refine mem_filter.mpr ⟨hx,A.log x T,A.log x t,A.completion x hb' hc',
    A.log_mono x reg.horizon,?_⟩
  have hm : (univ \ A.team).card = n-h := by
    rw [card_sdiff (subset_univ _),A.size]
    simp
  simp_rw [A.coupled_loss x hs reg.cap,← hm]
  exact le_of_not_gt fun h => hd (mem_filter.mpr ⟨hx,h⟩)

end Plan
end StateMaximum.RandomBlock
