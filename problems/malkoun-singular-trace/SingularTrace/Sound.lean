import SingularTrace.Target

/-! # Soundness of the trace certificate -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace

/-- Grids for A, N, N, P, followed by the terms killed by N P = 0. -/
def checkExpansion (h : Route) (q₀ q₁ q₂ q₃ : Grid) (tails : List Relation)
    (scale : ℤ) : Bool :=
  (Tally.add (gridTerms h q₀ 0) (.add (gridTerms h q₁ 3)
    (.add (gridTerms h q₂ 3) (.add (positiveGrid h q₃)
      (.add (.collect tails (cancel h)) (target h (-scale))))))).isZero

noncomputable section

open TraceSchur.Quintic.Six
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Uni ι)

private theorem positive_orbit {u : Six ι} (h : All Ready u)
    {q : Grid} (hq : Grams (ι := ι) q) (D : Six ι → Mat ι)
    (hw : ∀ v, Ready v → (D v).PosSemidef) :
    0 ≤ orbit (fun v => block W v q (D v)) u := by
  have w (v : Six ι) (hv : v.Ready) : 0 ≤ block W v q (D v) := hq _ (hw v hv) _
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (w _ h₁) (w _ h₂)) (w _ h₃)) (w _ h₄)) (w _ h₅)) (w _ h₆)

theorem expansion_sound {u : Six ι} (hu : u.Herm) (h : All Ready u)
    {hint : Route} {tails : List Relation} {k : ℤ}
    {g₀ g₁ g₂ g₃ : Grid}
    (h₀ : Grams (ι := ι) g₀) (h₁ : Grams (ι := ι) g₁)
    (h₂ : Grams (ι := ι) g₂) (h₃ : Grams (ι := ι) g₃)
    (hk : 0 < k) (hc : checkExpansion hint g₀ g₁ g₂ g₃ tails k = true) :
    0 ≤ gap W u.a u.b u.c := by
  have ho : All Ortho u := by
    rcases h with ⟨a,b,c,d,e,f⟩
    exact ⟨a.2.2.2,b.2.2.2,c.2.2.2,d.2.2.2,e.2.2.2,f.2.2.2⟩
  have posA (v : Six ι) (hr : Ready v) : (v.get 0).PosSemidef := hr.1
  have posX (v : Six ι) (hr : Ready v) : (v.get 3).PosSemidef := hr.2.1
  unfold checkExpansion at hc
  have e := Tally.sound hc (SingularTrace.price W u)
  simp only [Tally.eval_add, grid_eval W hu, positive_eval W hu, Tally.eval_collect,
    cancel_eval W hu ho, total_zero, target_eval W hu, Int.cast_neg] at e
  have H := add_nonneg (positive_orbit W h h₀ _ posA)
    (add_nonneg (positive_orbit W h h₁ _ posX)
      (add_nonneg (positive_orbit W h h₂ _ posX) (positive_orbit W h h₃ p (fun _ z => z.2.2.1))))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < k by exact_mod_cast hk)
  linarith only [e,H]

/- We use the same localizing weights as for the quintic Schur problem.
The three elementary setup lemmas mirror TraceSchur.Quintic.Reduce. -/
private theorem auxiliary {A B C : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) :
    ∃ X : Mat ι, X.PosSemidef ∧ ((4 : ℤ) • A - B - C + X).PosSemidef ∧
      X * ((4 : ℤ) • A - B - C + X) = 0 := by
  have ht : ((4 : ℤ) • A - B - C).IsHermitian := by
    show ((4 : ℤ) • A - B - C)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, ha.eq, hb.eq, hc.eq]
  obtain ⟨P,N,hp,hn,ho,he⟩ := TraceSchur.split ht
  refine ⟨N,hn,?_,?_⟩
  · rw [he, sub_add_cancel]
    exact hp
  · rw [he, sub_add_cancel]
    simpa [conjTranspose_mul, hp.1.eq, hn.1.eq] using congrArg Matrix.conjTranspose ho

omit [DecidableEq ι] in
private theorem readyFlip {v : Six ι} (h : Ready v) : Ready v.flip := by
  have e : v.flip.p = v.p := congrArg (· + v.x)
    (sub_right_comm ((4 : ℤ) • v.a) v.c v.b)
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [e]
    exact h.2.2.1
  · unfold Ortho
    rw [e]
    exact h.2.2.2

omit [DecidableEq ι] in
private theorem readyAll {v : Six ι} (h : Ready v) (k : Ready v.next) (l : Ready v.next.next) :
    All Ready v := ⟨h, k, l, readyFlip h, readyFlip l, readyFlip k⟩

theorem weighted_bound {hint : Route} {tails : List Relation} {k : ℤ}
    {g₀ g₁ g₂ g₃ : Grid}
    (h₀ : Grams (ι := ι) g₀) (h₁ : Grams (ι := ι) g₁)
    (h₂ : Grams (ι := ι) g₂) (h₃ : Grams (ι := ι) g₃)
    (hk : 0 < k) (hc : checkExpansion hint g₀ g₁ g₂ g₃ tails k = true)
    {A B C : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    0 ≤ gap W A B C := by
  obtain ⟨X,hx,pa,xa⟩ := auxiliary a.1 b.1 c.1
  obtain ⟨Y,hy,pb,yb⟩ := auxiliary b.1 c.1 a.1
  obtain ⟨Z,hz,pc,zc⟩ := auxiliary c.1 a.1 b.1
  let u : Six ι := ⟨A,B,C,X,Y,Z⟩
  have hu : u.Herm := by
    intro i
    fin_cases i
    · exact a.1
    · exact b.1
    · exact c.1
    · exact hx.1
    · exact hy.1
    · exact hz.1
  have hr : All Ready u := readyAll (v := u) ⟨a,hx,pa,xa⟩ ⟨b,hy,pb,yb⟩ ⟨c,hz,pc,zc⟩
  exact expansion_sound W (u := u) (hint := hint) (tails := tails) (k := k)
    (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) hu hr h₀ h₁ h₂ h₃ hk hc

end
end SingularTrace
