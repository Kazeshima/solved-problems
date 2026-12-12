import TraceSchur.Quintic.Combine

/-! # Realising the three extra letters by spectral calculus -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Quintic

open Six

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem auxiliary {A B C : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) :
    ∃ X : Mat ι, X.PosSemidef ∧ ((4 : ℤ) • A - B - C + X).PosSemidef ∧
      X * ((4 : ℤ) • A - B - C + X) = 0 := by
  have ht : ((4 : ℤ) • A - B - C).IsHermitian := by
    show ((4 : ℤ) • A - B - C)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, ha.eq, hb.eq, hc.eq]
  obtain ⟨P,N,hp,hn,ho,he⟩ := split ht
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

theorem certificate_sound {hint : Hint} {tails : List ZeroTerm} {k : ℤ}
    {g₀ g₁ g₂ g₃ g₄ : Grid}
    (h₀ : Grams (ι := ι) g₀) (h₁ : Grams (ι := ι) g₁)
    (h₂ : Grams (ι := ι) g₂) (h₃ : Grams (ι := ι) g₃) (h₄ : Grams (ι := ι) g₄)
    (hk : 0 < k) (hc : checkIdentity hint g₀ g₁ g₂ g₃ g₄ tails k = true)
    {A B C : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    0 ≤ tr (schur 3 A B C) := by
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
  exact identity_sound (u := u) (hint := hint) (tails := tails) (k := k)
    (g₀ := g₀) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (g₄ := g₄) hu hr h₀ h₁ h₂ h₃ h₄ hk hc

end TraceSchur.Quintic
