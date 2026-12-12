import StateMaximum.Designations
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.GroupTheory.Perm.Basic

/-!
Enumerate the random markets by permutations of the common h-set.
All positions within the block are sampled, although only positions
b+1 through h will be inspected. This gives strict complete lists.
-/

open Finset StableMatching
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock
variable {n h b : ℕ} (hn : h ≤ n)

abbrev Rows (n h : ℕ) := Agent n → Equiv.Perm (Fin h)

def site (hn : h ≤ n) (r : Fin h) : Agent n := ⟨r.val,r.isLt.trans_le hn⟩

theorem site_inj : Function.Injective (site hn) := by
  intro i j he
  exact Fin.ext (congrArg (fun r : Agent n => r.val) he)

def block (hn : h ≤ n) := univ.image (site hn)

@[simp] theorem block_card : (block hn).card = h := by
  rw [block,card_image_of_injective _ (site_inj hn)]
  simp

theorem in_block (r : Agent n) : r ∈ block hn ↔ r.val < h := by
  constructor
  · intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact i.isLt
  · intro hr
    exact mem_image.mpr ⟨⟨r.val,hr⟩,mem_univ _,rfl⟩

variable (x : Rows n h)

def order (e : Event n) : ℕ :=
  if hr : e.2.val < h then ((x e.1).symm ⟨e.2.val,hr⟩).val else e.2.val

theorem order_lt {e : Event n} (hr : e.2.val < h) : order x e < h := by
  rw [order,dif_pos hr]
  exact Fin.isLt _

theorem order_site (p : Agent n) (i : Fin h) :
    order x (p,site hn (x p i)) = i.val := by
  have he : (site hn (x p i)).val < h := (x p i).isLt
  rw [order,dif_pos he]
  exact congrArg Fin.val ((x p).symm_apply_apply i)

def lists : Market n where
  ask := order x
  keep e := e.1.val
  ask_inj := by
    rintro ⟨p,r⟩ ⟨q,s⟩ hq he
    change p = q at hq
    subst q
    congr 1
    apply Fin.ext
    unfold order at he
    split_ifs at he with hr hs hs
    · exact congrArg (fun i : Fin h => i.val) ((x p).symm.injective (Fin.ext he))
    · have hlt : order x (p,r) < h := order_lt x hr
      rw [order,dif_pos hr] at hlt
      exact False.elim (hs (he ▸ hlt))
    · have hlt : order x (p,s) < h := order_lt x hs
      rw [order,dif_pos hs] at hlt
      exact False.elim (hr (he.symm ▸ hlt))
    · exact he
  keep_inj := fun h e => Prod.ext (Fin.ext e) h

theorem initial : (lists x).Initial (block hn) := by
  intro f e hp hf he
  rw [in_block] at hf he
  refine ⟨hp,?_⟩
  change order x f < order x e
  conv_rhs => rw [order,dif_neg he]
  exact (order_lt x hf).trans_le (le_of_not_gt he)

theorem site_position (p : Agent n) (i : Fin h) :
    (lists x).position (p,site hn (x p i)) = i.val + 1 := by
  let f := fun j => site hn (x p j)
  have he : univ.filter (fun r : Agent n => order x (p,r) ≤ order x (p,site hn (x p i))) =
      (Iic i).image f := by
    ext r
    rw [mem_filter,order_site]
    constructor
    · intro hr
      have ht : r.val < h := by
        by_contra ht
        have hu := hr.2
        rw [order,dif_neg ht] at hu
        exact ht (hu.trans_lt i.isLt)
      refine mem_image.mpr ⟨(x p).symm ⟨r.val,ht⟩,mem_Iic.mpr ?_,?_⟩
      · have hu := hr.2
        rw [order,dif_pos ht] at hu
        exact hu
      · unfold f
        rw [Equiv.apply_symm_apply]
        rfl
    · intro hr
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      refine ⟨mem_univ _,?_⟩
      unfold f
      rw [order_site]
      change j ≤ i
      exact mem_Iic.mp hj
  have hi : Function.Injective f := (site_inj hn).comp (x p).injective
  change (univ.filter (fun r : Agent n => order x (p,r) ≤ order x (p,site hn (x p i)))).card = _
  rw [he,card_image_of_injective _ hi,Fin.card_Iic]

theorem site_target (p : Agent n) (i : Fin h) :
    (lists x).target i.val p = site hn (x p i) :=
  (lists x).target_of_position (site_position hn x p i)

end StateMaximum.RandomBlock
