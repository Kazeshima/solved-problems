import Transversal.Model

/-!
A balanced collection of words and its bitwise complement give the two
logical states. A phase bit handles a cross-term at distance two. The checks
allow the scalar detected by a local matrix to be nonzero.
-/

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

namespace Transversal

variable {n r : ℕ}

def amp (m w : ℕ) (p : Bool) : ℂ :=
  (if p then Complex.I else 1) * (Real.sqrt ((w : ℝ) / (2*m)) : ℂ)

theorem amp_sq (m w : ℕ) (p : Bool) :
    conj (amp m w p) * amp m w p = (w : ℂ) / (2*m) := by
  let t : ℝ := (w : ℝ) / (2*m)
  have he : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (w : ℂ) / (2*m) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold t; positivity)]
    simp [t]
  unfold amp
  cases p
  · simpa only [Bool.false_eq_true,if_false,one_mul,Complex.conj_ofReal] using he
  · simp only [if_true, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    exact he

theorem amp_cancel (m w w' : ℕ) (p p' : Bool) (hp : p ≠ p') (e : ℂ) :
    conj (amp m w p) * e * amp m w' p' + conj (amp m w' p') * e * amp m w p = 0 := by
  cases p <;> cases p' <;> simp [amp] at hp ⊢ <;> ring

theorem amp_swap (m w w' : ℕ) (p p' : Bool) (hp : p = p') (e : ℂ) :
    conj (amp m w p) * e * amp m w' p' = conj (amp m w' p') * e * amp m w p := by
  subst p'
  simp only [amp,map_mul,Complex.conj_ofReal]
  ring

/-- Sufficient certificate conditions. Bit weight on each column is half
the total. Pairwise distances control local errors, including the case of
two flipped positions. The last two conditions certify logical phases. -/
structure Valid (m : ℕ) (X : Fin r → Word n) (w : Fin r → ℕ)
    (p : Fin r → Bool) (a : Fin n → ℕ) : Prop where
  pos : 0 < m
  total : ∑ i, w i = 2*m
  balanced : ∀ j, (∑ i, if X i j then w i else 0) = m
  apart : ∀ i j, i ≠ j → 2 ≤ (changed (X i) (X j)).card
  align : ∀ i j, (changed (X i) (X j)).card = 2 → p i = p j
  cross : ∀ i j, 2 ≤ (changed (X i) (flip (X j))).card
  cancel : ∀ i j, (changed (X i) (flip (X j))).card = 2 → p i ≠ p j
  same : ∀ i, m ∣ ∑ j, if X i j then a j else 0
  coprime : (∑ j, a j).Coprime m

private theorem sparse_inner (X : Fin r → Word n) (a : Fin r → ℂ)
    (apart : ∀ i j, i ≠ j → 2 ≤ (changed (X i) (X j)).card) :
    innerC (expand X a) (expand X a) = ∑ i, conj (a i) * a i := by
  rw [innerC_expand]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    have h := apart i j (Ne.symm hji)
    have hne : X i ≠ X j := by
      intro he
      simp [he,changed_self] at h
    simp [hne]
  · simp

private def sgn (b : Bool) : ℂ := if b then -1 else 1

private theorem two_bits (F : Bool → Bool → ℂ) (u v : Bool) :
    2 * (F u v - F (!u) (!v)) =
      sgn u * (F false false - F true true + F false true - F true false) +
      sgn v * (F false false - F true true - F false true + F true false) := by
  cases u <;> cases v <;> simp only [sgn, Bool.not_false, Bool.not_true, if_true,
    Bool.false_eq_true, if_false] <;> ring

namespace Valid

variable {m : ℕ} {X : Fin r → Word n} {w : Fin r → ℕ} {p : Fin r → Bool} {a : Fin n → ℕ}
    (h : Valid m X w p a)

include h

private theorem signed_sum (j : Fin n) : ∑ i, (w i : ℂ) * sgn (X i j) = 0 := by
  have tr : ∀ i, (w i : ℂ) * sgn (X i j) =
      (w i : ℂ) - 2 * ↑(if X i j then w i else 0) := by
    intro i
    cases hx : X i j <;> simp [sgn]
    ring
  simp_rw [tr]
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, h.total, h.balanced]
  simp

private theorem diag_same (E : Operator n) (he : Local E) :
    ∑ i, (w i : ℂ) * E (X i) (X i) = ∑ i, (w i : ℂ) * E (flip (X i)) (flip (X i)) := by
  obtain ⟨j,k,F,hF⟩ := he
  let d := fun u v => F u v u v
  let A := d false false - d true true + d false true - d true false
  let B := d false false - d true true - d false true + d true false
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (2 : ℂ) *
      ((∑ i, (w i : ℂ) * E (X i) (X i)) -
       (∑ i, (w i : ℂ) * E (flip (X i)) (flip (X i)))) = 0 from ?_)).resolve_left (by norm_num)
  rw [← sum_sub_distrib, mul_sum]
  have te : ∀ i,
      2 * ((w i : ℂ) * E (X i) (X i) - (w i : ℂ) * E (flip (X i)) (flip (X i))) =
      (w i : ℂ) * sgn (X i j) * A + (w i : ℂ) * sgn (X i k) * B := by
    intro i
    rw [hF, hF, changed_self, changed_self, if_pos (empty_subset _), if_pos (empty_subset _)]
    rw [← mul_sub, mul_left_comm, ← mul_assoc]
    have hb : 2 * (d (X i j) (X i k) - d (!(X i j)) (!(X i k))) =
        sgn (X i j) * A + sgn (X i k) * B := two_bits d _ _
    change (w i : ℂ) * 2 * (d (X i j) (X i k) - d (!(X i j)) (!(X i k))) = _
    rw [mul_assoc, hb]
    ring
  simp_rw [te]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, h.signed_sum, h.signed_sum]
  simp

private theorem equal_diag (E : Operator n) (he : Local E) :
    pairing (expand X (fun i => amp m (w i) (p i))) E
      (expand X (fun i => amp m (w i) (p i))) =
    pairing (expand (fun i => flip (X i)) (fun i => amp m (w i) (p i))) E
      (expand (fun i => flip (X i)) (fun i => amp m (w i) (p i))) := by
  rw [pairing_expand, pairing_expand]
  conv_rhs => rw [sum_comm]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, ((w i : ℂ) * E (X i) (X i) - (w i : ℂ) * E (flip (X i)) (flip (X i))) /
          (2*m) := by
      refine sum_congr rfl ?_
      intro i _
      rw [← sum_sub_distrib, sum_eq_single i]
      · simp only [mul_right_comm _ _ (amp m (w i) (p i)), amp_sq]
        ring
      · intro j _ hji
        apply sub_eq_zero.mpr
        have gap := h.apart i j (Ne.symm hji)
        have hsw : E (X i) (X j) = E (flip (X j)) (flip (X i)) := by
          simpa using he.swap (x := X i) (y := flip (X j)) (by simpa using gap)
        rw [← hsw]
        rcases gap.eq_or_lt with heq | hlt
        · exact amp_swap _ _ _ _ _ (h.align i j heq.symm) _
        · rw [he.zero hlt]
          ring
      · simp
    _ = 0 := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, sum_sub_distrib, h.diag_same E he, sub_self, zero_mul]

private theorem cross_zero (E : Operator n) (he : Local E) :
    (∑ i, ∑ j, conj (amp m (w i) (p i)) * E (X i) (flip (X j)) * amp m (w j) (p j)) = 0 := by
  let f := fun i j => conj (amp m (w i) (p i)) * E (X i) (flip (X j)) * amp m (w j) (p j)
  have same : ∀ i j, f i j + f j i = 0 := by
    intro i j
    unfold f
    rw [← he.swap (h.cross i j)]
    rcases (h.cross i j).eq_or_lt with heq | hlt
    · exact amp_cancel _ _ _ _ _ (h.cancel i j heq.symm) _
    · rw [he.zero hlt]
      ring
  have hs : (∑ i, ∑ j, f i j) + (∑ j, ∑ i, f i j) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero ?_
    intro i _
    rw [← sum_add_distrib]
    exact sum_eq_zero (fun j _ => same i j)
  rw [sum_comm] at hs
  have ht := (mul_eq_zero.mp ((two_mul _).trans hs)).resolve_left (by norm_num)
  rw [sum_comm]
  exact ht

theorem code :
    Code (expand X (fun i => amp m (w i) (p i)))
      (expand (fun i => flip (X i)) (fun i => amp m (w i) (p i))) := by
  let v := fun i => amp m (w i) (p i)
  have gap : ∀ i j, i ≠ j → 2 ≤ (changed (flip (X i)) (flip (X j))).card := by
    intro i j hij
    rw [changed_flip]
    exact h.apart i j hij
  have unit : ∑ i, conj (v i) * v i = 1 := by
    unfold v
    simp_rw [amp_sq]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, h.total, ← div_eq_mul_inv]
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    simp [div_self, hm]
  refine ⟨(sparse_inner X v h.apart).trans unit,
    (sparse_inner (fun i => flip (X i)) v gap).trans unit, ?_, ?_⟩
  · rw [innerC_expand]
    refine sum_eq_zero ?_
    intro i _
    refine sum_eq_zero ?_
    intro j _
    have hne : X i ≠ flip (X j) := by
      intro hex
      have hh := h.cross i j
      simp [hex,changed_self] at hh
    simp [hne]
  intro E he
  refine ⟨?_,?_,?_⟩
  · exact h.equal_diag E he
  · rw [pairing_expand]
    exact h.cross_zero E he
  · rw [pairing_expand]
    have hh := h.cross_zero (fun x y => E y x) he.transpose
    refine Eq.trans ?_ hh
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro j _
    have hsw : E (flip (X j)) (X i) = E (flip (X i)) (X j) :=
      he.transpose.swap (h.cross i j)
    simp only [hsw]

omit h in
private theorem phase_pow (a : Fin n → ℕ) (ζ : ℂ) (x : Word n) :
    prodPhase (fun j => ζ ^ a j) x = ζ ^ (∑ j, if x j then a j else 0) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl ?_
  intro j _
  cases x j <;> simp

/-- One certificate realizes all positive divisors of its modulus on
the very same code. -/
theorem realized {k : ℕ} (hk : k ∣ m) : Realized n k := by
  have hkpos := Nat.pos_of_dvd_of_pos hk h.pos
  let ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hkpos.ne'
  let z := fun j => ζ ^ a j
  let η := ζ ^ (∑ j, a j)
  let v := fun i => amp m (w i) (p i)
  have hz0 : ∀ i, prodPhase z (X i) = 1 := by
    intro i
    rw [phase_pow]
    exact (hz.pow_eq_one_iff_dvd _).mpr (dvd_trans hk (h.same i))
  have hz1 : ∀ i, prodPhase z (flip (X i)) = η := by
    intro i
    have split : (∑ j, if X i j then a j else 0) +
        (∑ j, if (flip (X i)) j then a j else 0) = ∑ j, a j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      unfold flip
      cases X i j <;> simp
    have hw := hz0 i
    unfold z at hw ⊢
    rw [phase_pow] at hw ⊢
    unfold η
    rw [← split, pow_add, hw, one_mul]
  refine ⟨hkpos,expand X v,expand (fun i => flip (X i)) v,z,η,h.code,?_,
    hz.pow_of_coprime _ (Nat.Coprime.of_dvd_right hk h.coprime),?_,?_⟩
  · intro j
    simp [z,norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hkpos.ne']
  · intro x
    simpa using phase_expand X v z 1 hz0 x
  · exact phase_expand (fun i => flip (X i)) v z η hz1

end Valid
end Transversal
