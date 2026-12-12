import TraceSchur.Quintic.Collect

/-! # Soundness of the quintic certificate -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Quintic

/-- Linear combination of two-letter Gram matrices. -/
def linear (c : ℤ) (q : Grid) : Grid := fun i j => c * q i j

def weightedP (h : Hint) (q : Grid) : Tally :=
  .add (table h (linear 4 q) 0)
    (.add (table h (linear (-1) q) 1)
      (.add (table h (linear (-1) q) 2) (table h q 3)))

/-- The extra terms are zero by orthogonality. -/
def checkIdentity (h : Hint) (g₀ g₁ g₂ g₃ g₄ : Grid) (tails : List ZeroTerm)
    (scale : ℤ) : Bool :=
  (Tally.add (table h g₀ 0) (.add (table h g₁ 0)
    (.add (table h g₂ 3) (.add (table h g₃ 3)
      (.add (weightedP h g₄)
        (.add (.collect tails (relation h)) (goal h (-scale)))))))).isZero

noncomputable section

namespace Six

variable {ι : Type*} [Fintype ι]

theorem part_linear (u : Six ι) (q : Grid) (c : ℤ) (W : Mat ι) :
    u.part (linear c q) W = c * u.part q W := by
  simp only [part, form, linear, Int.cast_mul, mul_assoc, total_mul]

theorem weightedP_eval {u : Six ι} (hu : u.Herm) (h : Hint) (q : Grid) :
    (weightedP h q).eval u.price = orbit (fun v => v.part q v.p) u := by
  simp only [weightedP, Tally.eval_add, table_eval hu, orbit, part_linear,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, part_p]
  have ea (v : Six ι) : v.get 0 = v.a := rfl
  have eb (v : Six ι) : v.get 1 = v.b := rfl
  have ec (v : Six ι) : v.get 2 = v.c := rfl
  have ex (v : Six ι) : v.get 3 = v.x := rfl
  simp only [ea,eb,ec,ex]
  ring

variable [DecidableEq ι]

def summand (u : Six ι) : ℝ := tr (u.a ^ 3 * (u.a - u.b) * (u.a - u.c))

private theorem expand_summand (u : Six ι) :
    u.value ⟨0,0,0,0,0⟩ - u.value ⟨0,0,0,0,2⟩ - u.value ⟨0,0,0,1,0⟩ +
      u.value ⟨0,0,0,1,2⟩ = u.summand := by
  have h : u.a ^ 3 = u.a * u.a * u.a := by rw [pow_succ, pow_two]
  simp only [summand, h, sub_mul, mul_sub, tr_sub, mul_assoc]
  change tr (u.a * (u.a * (u.a * (u.a * u.a)))) - tr (u.a * (u.a * (u.a * (u.a * u.c)))) -
    tr (u.a * (u.a * (u.a * (u.b * u.a)))) + tr (u.a * (u.a * (u.a * (u.b * u.c)))) = _
  ring

private theorem flip_summand {u : Six ι} (hu : u.Herm) :
    u.flip.summand = u.summand := by
  have a : u.a.IsHermitian := hu 0
  have b : u.b.IsHermitian := hu 1
  have c : u.c.IsHermitian := hu 2
  have e := tr_star (u.a ^ 3 * (u.a - u.b) * (u.a - u.c))
  rw [conjTranspose_mul, conjTranspose_mul, (a.sub c).eq, (a.sub b).eq, (a.pow 3).eq,
    ← mul_assoc, tr_rot _ (u.a ^ 3), ← mul_assoc] at e
  exact e

theorem orbit_summand {u : Six ι} (hu : u.Herm) :
    orbit summand u = 2 * tr (schur 3 u.a u.b u.c) := by
  unfold orbit
  change u.summand + u.next.summand + u.next.next.summand + u.flip.summand +
    u.next.next.flip.summand + u.next.flip.summand = _
  rw [flip_summand hu, flip_summand hu.next.next, flip_summand hu.next]
  simp only [summand, next, schur, tr_add]
  ring

theorem goal_eval {u : Six ι} (hu : u.Herm) (h : Hint) (k : ℤ) :
    (goal h k).eval u.price = k * (2 * tr (schur 3 u.a u.b u.c)) := by
  rw [← orbit_summand hu]
  simp only [goal, Tally.eval_add, tick_eval hu, Int.cast_neg, sym, orbit, ← expand_summand]
  ring

def Grams (q : Grid) : Prop :=
  ∀ (W : Mat ι), W.PosSemidef → ∀ Z : ℕ → Mat ι, 0 ≤ form q (fun i j => pair W (Z i) (Z j))

def Ready (u : Six ι) : Prop :=
  u.a.PosSemidef ∧ u.x.PosSemidef ∧ u.p.PosSemidef ∧ u.Ortho

omit [DecidableEq ι] in
private theorem positive_orbit {u : Six ι} (h : All Ready u)
    {q : Grid} (hq : Grams (ι := ι) q) (W : Six ι → Mat ι)
    (hw : ∀ v, Ready v → (W v).PosSemidef) :
    0 ≤ orbit (fun v => v.part q (W v)) u := by
  have w (v : Six ι) (hv : v.Ready) : 0 ≤ v.part q (W v) := hq _ (hw v hv) _
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (w _ h₁) (w _ h₂)) (w _ h₃)) (w _ h₄)) (w _ h₅)) (w _ h₆)

theorem identity_sound {u : Six ι} (hu : u.Herm) (h : All Ready u)
    {hint : Hint} {tails : List ZeroTerm} {k : ℤ}
    {g₀ g₁ g₂ g₃ g₄ : Grid}
    (h₀ : Grams (ι := ι) g₀) (h₁ : Grams (ι := ι) g₁)
    (h₂ : Grams (ι := ι) g₂) (h₃ : Grams (ι := ι) g₃) (h₄ : Grams (ι := ι) g₄)
    (hk : 0 < k) (hc : checkIdentity hint g₀ g₁ g₂ g₃ g₄ tails k = true) :
    0 ≤ tr (schur 3 u.a u.b u.c) := by
  have ho : All Ortho u := by
    rcases h with ⟨a,b,c,d,e,f⟩
    exact ⟨a.2.2.2,b.2.2.2,c.2.2.2,d.2.2.2,e.2.2.2,f.2.2.2⟩
  have posA (v : Six ι) (hr : Ready v) : (v.get 0).PosSemidef := hr.1
  have posX (v : Six ι) (hr : Ready v) : (v.get 3).PosSemidef := hr.2.1
  unfold checkIdentity at hc
  have e := Tally.sound hc u.price
  simp only [Tally.eval_add, table_eval hu, weightedP_eval hu, Tally.eval_collect,
    relation_eval hu ho, total_zero, goal_eval hu, Int.cast_neg] at e
  have H := add_nonneg (positive_orbit h h₀ _ posA)
    (add_nonneg (positive_orbit h h₁ _ posA)
      (add_nonneg (positive_orbit h h₂ _ posX)
        (add_nonneg (positive_orbit h h₃ _ posX) (positive_orbit h h₄ p (fun _ z => z.2.2.1)))))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < k by exact_mod_cast hk)
  linarith only [e,H]

end Six
end
end TraceSchur.Quintic
