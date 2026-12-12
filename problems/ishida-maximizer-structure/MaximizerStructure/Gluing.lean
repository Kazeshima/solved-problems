import StateMaximum.Capped
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Direct sums of markets. We include explicit constructions so the
comparison of different sizes uses the same labelled Fin n model
as the state maximum.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {a b n : ℕ} {A : Market a} {B : Market b} {I : Market n}

/-- A copy of a component, with its proposers ranking every internal
receiver before the other ones. -/
structure Piece (A : Market a) (I : Market n) where
  map : Agent a → Agent n
  inj : Function.Injective map
  ask : ∀ p r, I.ask (map p,map r) = A.ask (p,r)
  keep : ∀ p r, I.keep (map p,map r) = A.keep (p,r)
  within : ∀ p r y, I.ask (map p,y) < I.ask (map p,map r) → ∃ z, map z = y

structure TwoPieces (A : Market a) (B : Market b) (I : Market n) where
  left : Piece A I
  right : Piece B I
  disjoint : ∀ i j, left.map i ≠ right.map j
  cover : ∀ x, (∃ i, left.map i = x) ∨ ∃ j, right.map j = x

def TwoPieces.flip (P : TwoPieces A B I) : TwoPieces B A I where
  left := P.right
  right := P.left
  disjoint i j := (P.disjoint j i).symm
  cover x := (P.cover x).symm

namespace Gluing

private def limit (F : Event a → ℕ) := ∑ e, F e

private theorem bounded (F : Event a → ℕ) (e : Event a) : F e ≤ limit F :=
  single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (mem_univ e)

private def score (F : Event a → ℕ) (G : Event b → ℕ)
    (x y : Agent a ⊕ Agent b) : ℕ :=
  match x, y with
  | .inl p, .inl q => F (p,q)
  | .inr p, .inr q => G (p,q)
  | .inl _, .inr q => limit F + 1 + q.val
  | .inr _, .inl q => limit G + 1 + q.val

private theorem strict (F : Event a → ℕ) (G : Event b → ℕ)
    (hf : ∀ p x y, F (p,x) = F (p,y) → x = y)
    (hg : ∀ p x y, G (p,x) = G (p,y) → x = y)
    {p x y : Agent a ⊕ Agent b} (h : score F G p x = score F G p y) :
    x = y := by
  cases p with
  | inl p =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (hf p x y h)
      | inr y => have := bounded F (p,x); simp only [score] at h; omega
    | inr x =>
      cases y with
      | inl y => have := bounded F (p,y); simp only [score] at h; omega
      | inr y => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))
  | inr p =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel h))
      | inr y => have := bounded G (p,y); simp only [score] at h; omega
    | inr x =>
      cases y with
      | inl y => have := bounded G (p,x); simp only [score] at h; omega
      | inr y => exact congrArg Sum.inr (hg p x y h)

private def split (a b : ℕ) : Agent (a+b) ≃ Agent a ⊕ Agent b := finSumFinEquiv.symm

private theorem asks (I : Market n) (p x y : Agent n)
    (h : I.ask (p,x) = I.ask (p,y)) : x = y :=
  congrArg Prod.snd (I.ask_inj (e := (p,x)) (f := (p,y)) rfl h)

private theorem keeps (I : Market n) (p x y : Agent n)
    (h : I.keep (x,p) = I.keep (y,p)) : x = y :=
  congrArg Prod.fst (I.keep_inj (e := (x,p)) (f := (y,p)) rfl h)

def combine (A : Market a) (B : Market b) : Market (a+b) where
  ask e := score A.ask B.ask (split a b e.1) (split a b e.2)
  keep e := score (A.keep ∘ Prod.swap) (B.keep ∘ Prod.swap) (split a b e.2) (split a b e.1)
  ask_inj := by
    intro e f hp h
    rw [hp] at h
    exact Prod.ext hp ((split a b).injective (strict A.ask B.ask (asks A) (asks B) h))
  keep_inj := by
    intro e f hr h
    rw [hr] at h
    exact Prod.ext ((split a b).injective
      (strict (A.keep ∘ Prod.swap) (B.keep ∘ Prod.swap) (keeps A) (keeps B) h)) hr

def pieces (A : Market a) (B : Market b) : TwoPieces A B (combine A B) where
  left := {
    map := fun p => (split a b).symm (.inl p)
    inj := fun _ _ h => Sum.inl.inj ((split a b).symm.injective h)
    ask := by intro p r; simp [combine,score]
    keep := by intro p r; simp [combine,score]
    within := by
      intro p r y h
      simp only [combine,Equiv.apply_symm_apply] at h
      cases he : split a b y with
      | inl z => exact ⟨z,by rw [← he,Equiv.symm_apply_apply]⟩
      | inr z =>
        rw [he] at h
        have := bounded A.ask (p,r)
        simp only [score] at h
        omega
  }
  right := {
    map := fun p => (split a b).symm (.inr p)
    inj := fun _ _ h => Sum.inr.inj ((split a b).symm.injective h)
    ask := by intro p r; simp [combine,score]
    keep := by intro p r; simp [combine,score]
    within := by
      intro p r y h
      simp only [combine,Equiv.apply_symm_apply] at h
      cases he : split a b y with
      | inr z => exact ⟨z,by rw [← he,Equiv.symm_apply_apply]⟩
      | inl z =>
        rw [he] at h
        have := bounded B.ask (p,r)
        simp only [score] at h
        omega
  }
  disjoint := by
    intro i j h
    have := (split a b).symm.injective h
    contradiction
  cover := by
    intro x
    cases he : split a b x with
    | inl i => exact .inl ⟨i,by change (split a b).symm (.inl i) = x; rw [← he,Equiv.symm_apply_apply]⟩
    | inr j => exact .inr ⟨j,by change (split a b).symm (.inr j) = x; rw [← he,Equiv.symm_apply_apply]⟩

end Gluing
end StableMatching.Market
