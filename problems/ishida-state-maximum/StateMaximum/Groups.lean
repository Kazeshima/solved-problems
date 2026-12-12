import StateMaximum.Protection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A deterministic construction. Put W first on every list, with one
designated receiver last inside W. Receivers prefer their designators.
Every transversal of the designation classes protects an h-sided grid.
-/

open Finset
open StableMatching
open scoped Classical
noncomputable section

namespace StateMaximum
variable {n h g : ℕ}

def groupAsk (W : Finset (Agent n)) (tag : Agent n → Agent n) (e : Event n) : ℕ :=
  if e.2 ∈ W then
    if e.2 = tag e.1 then n + e.2.val else e.2.val
  else 2*n + e.2.val

def groupKeep (tag : Agent n → Agent n) (e : Event n) : ℕ :=
  if e.2 = tag e.1 then n + e.1.val else e.1.val

def grouped (W : Finset (Agent n)) (tag : Agent n → Agent n) : Market n where
  ask := groupAsk W tag
  keep := groupKeep tag
  ask_inj := by
    intro e f hp he
    apply Prod.ext hp
    apply Fin.ext
    unfold groupAsk at he
    split_ifs at he <;> omega
  keep_inj := by
    intro e f hr he
    refine Prod.ext (Fin.ext ?_) hr
    unfold groupKeep at he
    split_ifs at he <;> omega

private theorem early (W : Finset (Agent n)) (tag : Agent n → Agent n) (p r : Agent n)
    (ht : tag p ∈ W) (h : r ∉ W ∨ r = tag p) :
    W.card ≤ (grouped W tag).position (p,r) := by
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change groupAsk W tag (p,s) ≤ groupAsk W tag (p,r)
  rcases h with hr | rfl
  · simp only [groupAsk,if_pos hs,if_neg hr]
    split <;> omega
  · simp only [groupAsk,if_pos hs,if_pos ht,if_true]
    split
    · rename_i he
      rw [he]
    · omega

theorem transversal {W H : Finset (Agent n)} {tag : Agent n → Agent n}
    (ht : ∀ p, tag p ∈ W)
    (hinj : Set.InjOn tag (↑H : Set (Agent n)))
    (hs : H.image tag = W) :
    (grouped W tag).Protects H tag (fun _ => W.card - 1) := by
  intro p r hp
  have hw : 0 < W.card := card_pos.mpr ⟨_,ht p⟩
  have hm : r ∈ W ∧ (r = tag p → p ∈ H) := by
    rw [Market.Permitted] at hp
    by_cases h : p ∈ H
    · refine ⟨?_,fun _ => h⟩
      by_contra hn
      simp only [grouped,groupAsk,if_pos h,if_neg hn,if_pos (ht p),if_true] at hp
      omega
    · rw [if_neg h] at hp
      have hh : ¬(r ∉ W ∨ r = tag p) := by
        intro hr
        have := early W tag p r (ht p) hr
        omega
      exact ⟨by_contra (fun hn => hh (.inl hn)),fun he => False.elim (hh (.inr he))⟩
  refine ⟨mem_image.mp (show r ∈ H.image tag by rw [hs]; exact hm.1),?_⟩
  intro q hq he
  change groupKeep tag (p,r) ≤ groupKeep tag (q,r)
  by_cases h : r = tag p
  · have hpq := hinj (hm.2 h) hq (h.symm.trans he.symm)
    rw [hpq]
  · simp only [groupKeep,if_neg h,if_pos he.symm]
    omega

private def place (hn : g*h ≤ n) (f : Fin h → Fin g) (i : Fin h) : Agent n :=
  ⟨i.val + (f i).val * h,by
    have hu := Nat.mul_le_mul_right h (f i).isLt
    rw [Nat.succ_mul] at hu
    omega⟩

private def site (hh : 0 < h) (hle : h ≤ n) (p : Agent n) : Agent n :=
  ⟨p.val % h,lt_of_lt_of_le (Nat.mod_lt _ hh) hle⟩

private def groupSite (hle : h ≤ n) (i : Fin h) : Agent n :=
  ⟨i.val,lt_of_lt_of_le i.isLt hle⟩

private theorem place_site (hh : 0 < h) (hle : h ≤ n) (hn : g*h ≤ n)
    (f : Fin h → Fin g) (i : Fin h) :
    site hh hle (place hn f i) = groupSite hle i := by
  apply Fin.ext
  change (i.val + (f i).val * h) % h = i.val
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]

private theorem transversals_inj (hh : 0 < h) (hle : h ≤ n) (hn : g*h ≤ n) :
    Function.Injective (fun f : Fin h → Fin g => univ.image (place hn f)) := by
  intro f f' he
  dsimp only at he
  funext i
  have hi : place hn f i ∈ univ.image (place hn f') := by
    rw [← he]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  have heq := congrArg (site hh hle) hj
  rw [place_site,place_site] at heq
  have hji : j = i := Fin.ext (congrArg (fun x : Agent n => x.val) heq)
  subst j
  have hu := congrArg Fin.val hj
  change i.val + (f' i).val * h = i.val + (f i).val * h at hu
  exact Fin.ext ((Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel hu)).symm)

/-- In an n by n market the bound holds whenever g disjoint copies
of every one of h types fit. There can be arbitrarily many leftovers. -/
theorem deterministic (hh : 0 < h) (hg : 0 < g) (hn : g*h ≤ n) :
    ∃ I : Market n, g^h * h^(n-h) ≤ I.states.card := by
  have hle : h ≤ n := le_trans (Nat.le_mul_of_pos_left h hg) hn
  let W := univ.image (groupSite hle)
  let tag := site hh hle
  let F := (univ : Finset (Fin h → Fin g)).image (fun f => univ.image (place hn f))
  have hW : W.card = h := by
    have hinj : Function.Injective (groupSite hle) := fun i j he => Fin.ext (congrArg (fun x : Agent n => x.val) he)
    simp [W,card_image_of_injective _ hinj]
  have hF : F.card = g^h := by
    unfold F
    rw [card_image_of_injective _ (transversals_inj hh hle hn)]
    simp [Fintype.card_pi]
  have hw : ∀ p, tag p ∈ W := by
    intro p
    exact mem_image.mpr ⟨⟨p.val % h,Nat.mod_lt _ hh⟩,mem_univ _,rfl⟩
  refine ⟨grouped W tag,?_⟩
  have total : (∑ _H ∈ F, h^(n-h)) = g^h * h^(n-h) := by simp [hF]
  rw [← total]
  apply Market.family_lower
  intro H hH
  obtain ⟨f,_,rfl⟩ := mem_image.mp hH
  have himg : (univ.image (place hn f)).image tag = W := by
    rw [image_image]
    exact image_congr (fun i _ => place_site hh hle hn f i)
  have hinj : Set.InjOn tag (↑(univ.image (place hn f)) : Set (Agent n)) := by
    intro p hp q hq he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    unfold tag at he
    rw [place_site,place_site] at he
    exact congrArg (place hn f) (Fin.ext (congrArg (fun x : Agent n => x.val) he))
  refine ⟨tag,fun _ => W.card-1,transversal hw hinj himg,?_⟩
  have hc : (univ.image (place hn f)).card = h := by
    rw [← card_image_of_injOn hinj,himg,hW]
  rw [prod_const,card_sdiff (subset_univ _),hc,hW,Nat.sub_add_cancel hh]
  simp

end StateMaximum
