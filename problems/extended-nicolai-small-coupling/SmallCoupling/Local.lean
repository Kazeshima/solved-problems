import SmallCoupling.Contraction

/-! Parity and support of finite CAR polynomials. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

def sign (p q : Bool) : ℝ := if p && q then -1 else 1

def Swaps (p q : Bool) (a b : Op V) : Prop := a*b = sign p q • (b*a)

section Rules
omit [CompleteSpace V]

variable {p q r : Bool} {a b d : Op V}

theorem Swaps.flip (h : Swaps p q a b) : Swaps q p b a := by
  unfold Swaps at *
  rw [h, smul_smul, show sign q p * sign p q = 1 by cases p <;> cases q <;> simp [sign],
    one_smul]

theorem Swaps.add (h : Swaps p r a d) (k : Swaps p r b d) : Swaps p r (a+b) d := by
  unfold Swaps at *
  rw [add_mul, h, k, mul_add, smul_add]

theorem Swaps.smul (h : Swaps p q a b) (t : ℝ) : Swaps p q (t • a) b := by
  unfold Swaps at *
  rw [smul_mul_assoc, h, mul_smul_comm, smul_comm t]

theorem Swaps.mul (h : Swaps p r a d) (k : Swaps q r b d) :
    Swaps (xor p q) r (a*b) d := by
  unfold Swaps at *
  rw [mul_assoc, k, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc]
  congr 1
  cases p <;> cases q <;> cases r <;> simp [sign]

theorem swap_odd : Swaps true true a b ↔ ac a b = 0 := by
  simp [Swaps, ac, sign, eq_neg_iff_add_eq_zero]

theorem swap_even : Swaps p false a b ↔ comm a b = 0 := by
  simp [Swaps, comm, sign, sub_eq_zero]

end Rules

namespace Chain

variable {n : ℕ} (L : Chain n V)

/-- Generator, including both choices of adjoint. -/
inductive Letter (i : ZMod n) : Op V → Prop
  | x : Letter i (L.x i)
  | edge : Letter i (L.h i)
  | xd : Letter i (star (L.x i))
  | hd : Letter i (star (L.h i))

inductive Local (s : Finset (ZMod n)) : Bool → Op V → Prop
  | atom {i a} : i ∈ s → L.Letter i a → Local s true a
  | zero {p} : Local s p 0
  | one : Local s false 1
  | add {a b p} : Local s p a → Local s p b → Local s p (a+b)
  | smul {a p} (t : ℝ) : Local s p a → Local s p (t • a)
  | mul {a b p q} : Local s p a → Local s q b → Local s (xor p q) (a*b)

variable {L} {s t : Finset (ZMod n)} {a b : Op V} {p q : Bool} {i j : ZMod n}

theorem Letter.adj (h : L.Letter i a) : L.Letter i (star a) := by
  cases h
  · exact .xd
  · exact .hd
  · rw [star_star]; exact .x
  · rw [star_star]; exact .edge

theorem Letter.swap (ha : L.Letter i a) (hb : L.Letter j b) (h : i ≠ j) :
    Swaps true true a b := by
  rw [swap_odd]
  cases ha <;> cases hb
  · exact L.xx _ _
  · exact L.xh _ _
  · simp [L.xd, h]
  · exact L.xhd _ _
  · exact L.hx _ _
  · exact L.hh _ _
  · exact L.hxd _ _
  · simp [L.hd, h]
  · rw [ac_symm, L.xd, if_neg h.symm]
  · rw [ac_symm, L.hxd]
  · exact ac_star_zero (L.xx _ _)
  · exact ac_star_zero (L.xh _ _)
  · rw [ac_symm, L.xhd]
  · rw [ac_symm, L.hd, if_neg h.symm]
  · exact ac_star_zero (L.hx _ _)
  · exact ac_star_zero (L.hh _ _)

namespace Local

theorem mono (h : L.Local s p a) (hst : s ⊆ t) : L.Local t p a := by
  induction h with
  | atom hi h => exact .atom (hst hi) h
  | zero => exact .zero
  | one => exact .one
  | add _ _ u v => exact .add u v
  | smul r _ u => exact .smul r u
  | mul _ _ u v => exact .mul u v

theorem adj (h : L.Local s p a) : L.Local s p (star a) := by
  induction h with
  | atom hi h => exact .atom hi h.adj
  | zero => rw [star_zero]; exact .zero
  | one => rw [star_one]; exact .one
  | add _ _ u v => rw [star_add]; exact .add u v
  | smul r _ u => rw [star_smul, star_trivial]; exact .smul r u
  | mul _ _ u v => rw [star_mul, Bool.xor_comm]; exact .mul v u

theorem sub (x : L.Local s p a) (y : L.Local s p b) : L.Local s p (a-b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using x.add (y.smul (-1))

theorem sum {ι : Type} (r : Finset ι) (f : ι → Op V) (h : ∀ i ∈ r, L.Local s p (f i)) :
    L.Local s p (∑ i ∈ r, f i) :=
  Finset.sum_induction f (L.Local s p) (fun _ _ => add) zero h

theorem over_letters (ha : L.Local s p a)
    (test : ∀ i ∈ s, ∀ x, L.Letter i x → Swaps true q x b) : Swaps p q a b := by
  induction ha with
  | atom hi h => exact test _ hi _ h
  | zero => simp [Swaps]
  | one => simp [Swaps, sign]
  | add _ _ u v => exact u.add v
  | smul r _ u => exact u.smul r
  | mul _ _ u v => exact u.mul v

theorem swap (ha : L.Local s p a) (hb : L.Local t q b) (h : Disjoint s t) :
    Swaps p q a b := by
  refine ha.over_letters fun i hi x hx => Swaps.flip ?_
  refine hb.over_letters fun j hj y hy => hy.swap hx ?_
  intro e
  exact Finset.disjoint_left.mp h hi (e ▸ hj)

end Local
end Chain
end SmallCoupling
