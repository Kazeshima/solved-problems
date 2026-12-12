import PoweredCatalan.Statistics
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Distribute the ordered alphabet between the two components. -/

namespace PoweredCatalan
open Finset

inductive Shard : Word → Word → Word → Prop
  | nil : Shard [] [] []
  | left (x : ℕ) {p r a} : Shard p r a → Shard (x::p) r (x::a)
  | right (x : ℕ) {p r a} : Shard p r a → Shard p (x::r) (x::a)

def splits : Word → Finset (Word × Word)
  | [] => {([],[])}
  | x::a => ((splits a).image (fun z => (x::z.1,z.2))) ∪
      ((splits a).image (fun z => (z.1,x::z.2)))

variable {p r a : Word} {x M : ℕ}

theorem mem_splits : (p,r) ∈ splits a ↔ Shard p r a := by
  induction a generalizing p r with
  | nil =>
    constructor
    · intro h
      rw [splits,mem_singleton] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact .nil
    · intro h
      cases h
      exact mem_singleton_self _
  | cons x a ih =>
    rw [splits,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨⟨p,r⟩,h,e⟩|⟨⟨p,r⟩,h,e⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact .left x (ih.mp h)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact .right x (ih.mp h)
    · intro h
      cases h with
      | left x h => exact .inl ⟨_,ih.mpr h,rfl⟩
      | right x h => exact .inr ⟨_,ih.mpr h,rfl⟩

namespace Shard

theorem lengths (h : Shard p r a) : p.length + r.length = a.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem subLeft (h : Shard p r a) : p.Sublist a := by
  induction h with
  | nil => exact .slnil
  | left x _ ih => exact .cons₂ x ih
  | right x _ ih => exact .cons x ih

theorem subRight (h : Shard p r a) : r.Sublist a := by
  induction h with
  | nil => exact .slnil
  | left x _ ih => exact .cons x ih
  | right x _ ih => exact .cons₂ x ih

theorem perm (h : Shard p r a) : (p++r).Perm a := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .cons x ih
  | right x _ ih => exact List.perm_middle.trans (.cons x ih)

theorem mem (h : Shard p r a) : x ∈ a ↔ x ∈ p ∨ x ∈ r :=
  h.perm.mem_iff.symm.trans List.mem_append

theorem unique {q s : Word} (h : Shard p r a) (g : Shard q s a)
    (h₁ : p.Perm q) (h₂ : r.Perm s) (ha : a.Nodup) : p = q ∧ r = s := by
  induction h generalizing q s with
  | nil => cases g; trivial
  | left x h ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp ha
    cases g with
    | left _ g =>
      obtain ⟨rfl,rfl⟩ := ih g h₁.cons_inv h₂ ht
      trivial
    | right _ g => exact (hn (g.subLeft.subset (h₁.mem_iff.mp (.head _)))).elim
  | right x h ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp ha
    cases g with
    | right _ g =>
      obtain ⟨rfl,rfl⟩ := ih g h₁ h₂.cons_inv ht
      trivial
    | left _ g => exact (hn (g.subRight.subset (h₂.mem_iff.mp (.head _)))).elim

theorem exists_sort {l v : Word} (hp : (l++v).Perm a) :
    ∃ p r, Shard p r a ∧ l.Perm p ∧ v.Perm r := by
  induction a generalizing l v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hp.eq_nil
    exact ⟨[],[],.nil,.nil,.nil⟩
  | cons x a ih =>
    rcases List.mem_append.mp (hp.mem_iff.mpr (.head _)) with hl|hv
    · obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hl
      have hh := List.perm_middle (a:=x) (l₁:=b) (l₂:=c)
      have hs := ((hh.symm.append_right v).trans hp).cons_inv
      obtain ⟨p,r,h,h₁,h₂⟩ := ih hs
      exact ⟨_,_,.left x h,hh.trans (h₁.cons x),h₂⟩
    · obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hv
      have hh := List.perm_middle (a:=x) (l₁:=b) (l₂:=c)
      have hs := (List.perm_middle.symm.trans ((hh.symm.append_left l).trans hp)).cons_inv
      obtain ⟨p,r,h,h₁,h₂⟩ := ih hs
      exact ⟨_,_,.right x h,h₁,hh.trans (h₂.cons x)⟩

end Shard
end PoweredCatalan
