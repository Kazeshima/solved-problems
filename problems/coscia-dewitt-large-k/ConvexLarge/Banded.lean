import Mathlib.Data.List.Permutation
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-! Permutations with bounded forward displacement. Inserting a new
maximum in any of the last R+1 positions preserves the constraint. -/
namespace ConvexLarge
open List
open scoped Classical

def Banded (R : ℕ) (p : List ℕ) := ∀ i (hi : i < p.length), p[i] ≤ i+R

noncomputable def banded (R n : ℕ) :=
  ((range n).permutations.toFinset).filter (Banded R)

variable {R n i : ℕ} {p q : List ℕ}

theorem mem_banded : p ∈ banded R n ↔ p ~ range n ∧ Banded R p := by
  simp [banded,mem_permutations]

theorem banded_insert (hp : p ∈ banded R n) (hi : i ≤ n) (hr : n ≤ i+R) :
    p.insertIdx i n ∈ banded R (n+1) := by
  obtain ⟨hl,hb⟩ := mem_banded.mp hp
  have he : p.length=n := by simpa using hl.length_eq
  apply mem_banded.mpr
  constructor
  · rw [range_succ]
    exact (perm_insertIdx n p (by omega : i ≤ p.length)).trans
      ((hl.cons _).trans (perm_append_singleton _ _).symm)
  intro j hj
  rw [getElem_insertIdx]
  split
  · exact hb _ _
  split
  next hh => exact hh.symm ▸ hr
  next => exact (hb _ _).trans (by omega)

theorem insert_index (hp : p ∈ banded R n) (hi : i ≤ n) :
    (p.insertIdx i n).idxOf n = i := by
  have he : p.length=n := by simpa using (mem_banded.mp hp).1.length_eq
  have h : p.insertIdx i n ~ range (n+1) := by
    rw [range_succ]
    exact (perm_insertIdx n p (by omega : i ≤ p.length)).trans
      (((mem_banded.mp hp).1.cons _).trans (perm_append_singleton _ _).symm)
  have hn := h.nodup_iff.mpr nodup_range
  have hl : i < (p.insertIdx i n).length := by rw [length_insertIdx,if_pos (by omega)]; omega
  have hh := idxOf_getElem hn i hl
  rwa [getElem_insertIdx_self hl] at hh

theorem banded_step (hn : R ≤ n) :
    (banded R n).card * (R+1) ≤ (banded R (n+1)).card := by
  let f (z : ↥(banded R n) × Fin (R+1)) : ↥(banded R (n+1)) :=
    ⟨z.1.val.insertIdx (n-z.2.val) n,banded_insert z.1.property (by omega)
      (by have := z.2.isLt; omega)⟩
  have hh (z : ↥(banded R n) × Fin (R+1)) :
      (f z).val.idxOf n = n-z.2.val := insert_index z.1.property (by omega)
  have hi : Function.Injective f := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    have hl := (hh (p,i)).symm.trans ((congrArg (fun r => r.val.idxOf n) he).trans (hh (q,j)))
    have he' : i=j := by
      change n-i.val=n-j.val at hl
      apply Fin.ext
      omega
    subst j
    have ht := congrArg (fun z => z.val.eraseIdx (n-i.val)) he
    simp only [f,eraseIdx_insertIdx] at ht
    exact Prod.ext (Subtype.ext ht) rfl
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

theorem banded_count (hn : R ≤ n) :
    (R+1)^(n-R)*R.factorial ≤ (banded R n).card := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : banded R R=(range R).permutations.toFinset := by
      ext p
      rw [mem_banded,mem_toFinset,mem_permutations]
      refine and_iff_left_of_imp (fun hp i hi => ?_)
      have hh := mem_range.mp (hp.mem_iff.mp (getElem_mem hi))
      omega
    rw [he,toFinset_card_of_nodup (nodup_permutations _ nodup_range),
      length_permutations,length_range,Nat.sub_self,pow_zero,one_mul]
  | succ n hn ih =>
    rw [Nat.succ_sub hn,pow_succ,Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ ih).trans (banded_step hn)

end ConvexLarge
