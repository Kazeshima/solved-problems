import PoweredCatalan
import Mathlib.Tactic.Ring

/-!
A convolution of functions of an alphabet and a cut. Each letter of
the alphabet is assigned to exactly one argument. The second argument
also treats the letters below the first argument's maximum as low.
-/

namespace LastEntry
open PoweredCatalan Finset

abbrev Series := ℕ → Word → ℤ

def distribute : Word → (Word → Word → ℤ) → ℤ
  | [], f => f [] []
  | x::a, f => distribute a (fun l r => f (x::l) r) +
      distribute a (fun l r => f l (x::r))

variable {a p r : Word} {x t M : ℕ}

theorem dist_add (a : Word) (f g : Word → Word → ℤ) :
    distribute a (fun p r => f p r + g p r) = distribute a f + distribute a g := by
  induction a generalizing f g with
  | nil => rfl
  | cons x a ih =>
    simp only [distribute]
    rw [ih,ih]
    ring

theorem dist_mul (a : Word) (f : Word → Word → ℤ) (c : ℤ) :
    distribute a (fun p r => c * f p r) = c * distribute a f := by
  induction a generalizing f with
  | nil => rfl
  | cons x a ih =>
    simp only [distribute]
    rw [ih,ih,mul_add]

theorem dist_mul' (a : Word) (f : Word → Word → ℤ) (c : ℤ) :
    distribute a (fun p r => f p r * c) = distribute a f * c := by
  simp only [mul_comm _ c,dist_mul]

theorem dist_sum (ha : a.Nodup) (f : Word → Word → ℤ) :
    distribute a f = ∑ i ∈ splits a, f i.1 i.2 := by
  induction a generalizing f with
  | nil => simp [distribute,splits]
  | cons x a ih =>
    obtain ⟨hn,h⟩ := List.nodup_cons.mp ha
    rw [distribute,ih h,ih h,splits,sum_union]
    · rw [sum_image,sum_image]
      · rintro ⟨p,r⟩ _ ⟨q,s⟩ _ he
        simp at he
        rcases he with ⟨rfl,rfl⟩; rfl
      · rintro ⟨p,r⟩ _ ⟨q,s⟩ _ he
        simp at he
        rcases he with ⟨rfl,rfl⟩; rfl
    · apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨⟨p,r⟩,_,rfl⟩ := mem_image.mp hi
      obtain ⟨⟨q,s⟩,hq,he⟩ := mem_image.mp hj
      obtain ⟨rfl,_⟩ := Prod.mk.inj he
      exact hn ((mem_splits.mp hq).subLeft.subset (.head _))

theorem dist_assoc (a : Word) (f : Word → Word → Word → ℤ) :
    distribute a (fun p r => distribute r (fun q s => f p q s)) =
      distribute a (fun p r => distribute p (fun u v => f u v r)) := by
  induction a generalizing f with
  | nil => rfl
  | cons x a ih =>
    simp only [distribute]
    rw [dist_add,dist_add,ih,ih,ih]
    ring

theorem dist_snoc (a : Word) (x : ℕ) (f : Word → Word → ℤ) :
    distribute (a ++ [x]) f =
      distribute a (fun p r => f (p ++ [x]) r) +
      distribute a (fun p r => f p (r ++ [x])) := by
  induction a generalizing f with
  | nil => rfl
  | cons y a ih =>
    rw [List.cons_append,distribute,ih,ih]
    simp only [distribute,List.cons_append]
    ring

def conv (f g : Series) (t : ℕ) (a : Word) : ℤ :=
  distribute a (fun p r => f t r * g (max t (high r)) p)

scoped infixr:70 " ⋄ " => LastEntry.conv

theorem conv_sum (ha : a.Nodup) (f g : Series) (t : ℕ) :
    (f ⋄ g) t a =
      ∑ i ∈ splits a, f t i.2 * g (max t (high i.2)) i.1 :=
  dist_sum ha _

theorem high_split (h : Shard p r a) : high a = max (high p) (high r) := by
  induction h with
  | nil => rfl
  | left x _ ih => rw [high,ih,high,max_assoc]
  | right x _ ih => rw [high,ih,high,max_left_comm]

theorem conv_assoc (ha : a.Nodup) (f g h : Series) (t : ℕ) :
    ((f ⋄ g) ⋄ h) t a = (f ⋄ (g ⋄ h)) t a := by
  let k := fun p q r => f t r * g (max t (high r)) q *
      h (max (max t (high r)) (high q)) p
  calc
    _ = distribute a (fun p r => distribute r (fun q s => k p q s)) := by
      rw [conv_sum ha,dist_sum ha]
      apply sum_congr rfl
      rintro ⟨p,r⟩ hi
      have hr := (mem_splits.mp hi).subRight.nodup ha
      rw [conv_sum hr,dist_sum hr,sum_mul]
      apply sum_congr rfl
      rintro ⟨q,s⟩ hs
      simp only [k,high_split (mem_splits.mp hs)]
      rw [max_assoc,max_comm (high s)]
    _ = _ := by
      rw [dist_assoc]
      simp only [conv,k,mul_assoc,dist_mul]

end LastEntry
