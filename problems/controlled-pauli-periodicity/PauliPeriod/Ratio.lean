import PauliPeriod.Orbits

/-! The two eigenvalues in a ratio need not have the same orbit length.
Their odd factors can be discarded simultaneously. -/

namespace PauliPeriod

noncomputable section

open Function Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {n k r : ℕ} {σ : RingAut ℂ} {a c x y : ℂ}

theorem Eigen.short (h : Eigen A x) (d : Fintype.card V ≤ 2^n)
    (nz : c ≠ 0) (g : actMat σ A = c • A) :
    ∃ u : ℕ, Odd u ∧ IsPeriodicPt (sweep σ c) (2^n*u) x := by
  obtain ⟨p,hp,l,e⟩ := h.turn nz g
  obtain ⟨u,hu,t⟩ := odd_expand hp (l.trans d)
  exact ⟨u,hu,e.trans_dvd t⟩

theorem Eigen.bounded (h : Eigen A x) (d : Fintype.card V ≤ 2^n)
    (g : actMat (σ^(2^k)) A = A)
    (e : σ x = x^5) (t : x^(2^r) = 1) : x^(2^(k+n+2)) = 1 := by
  obtain ⟨u,hu,v⟩ := h.short d (c := 1) one_ne_zero (σ := σ^(2^k)) (by rw [g,one_smul])
  apply fifth_bound e t hu
  have E : sweep (σ^(2^k)) 1 = σ^[2^k] := by
    funext z
    rw [sweep,aut_iter,inv_one,one_mul]
  rw [E] at v
  change σ^[2^(k+n)*u] x = x
  rw [pow_add,mul_assoc,iterate_mul]
  exact v

theorem ratio_bound (hx : Eigen A x) (hy : Eigen A y) (d : Fintype.card V ≤ 2^n)
    (nz : c ≠ 0) (g : actMat (σ^(2^k)) A = c • A)
    (e : σ (x/y) = (x/y)^5) (t : (x/y)^(2^r) = 1) : (x/y)^(2^(k+n+2)) = 1 := by
  obtain ⟨u,hu,h⟩ := hx.short d nz g
  obtain ⟨v,hv,w⟩ := hy.short d nz g
  have p : IsPeriodicPt (sweep (σ^(2^k)) c) (2^n*(u*v)) x :=
    h.trans_dvd (by rw [← mul_assoc]; exact dvd_mul_right _ _)
  have q : IsPeriodicPt (sweep (σ^(2^k)) c) (2^n*(u*v)) y :=
    w.trans_dvd (by rw [mul_comm u,← mul_assoc]; exact dvd_mul_right _ _)
  have z := sweep_ratio (σ := σ^(2^k)) nz x y (2^n*(u*v))
  rw [p.eq,q.eq, ← aut_iter, ← pow_mul,aut_iter] at z
  apply fifth_bound e t (hu.mul hv)
  change σ^[2^(k+n)*(u*v)] (x/y) = x/y
  rw [pow_add,mul_assoc]
  exact z.symm

theorem spectral_power (d : Fintype.card V ≤ 2^n) (nz : c ≠ 0)
    (g : actMat (σ^(2^k)) A = c • A)
    (f : ∀ z : ℂ, z^(2^r) = 1 → σ z = z^5)
    (na : a ≠ 0) (p : A^(2^r) = a • 1) :
    ∃ b : ℂ, b ≠ 0 ∧ A^(2^(k+n+2)) = b • 1 := by
  apply collapse na p
  intro x y hx hy
  have px := hx.dyadic r
  have py := hy.dyadic r
  rw [p] at px py
  have t : (x/y)^(2^r) = 1 := by
    rw [div_pow,px.scalar,py.scalar,div_self na]
  have z := ratio_bound hx hy d nz g (f _ t) t
  have yn : y ≠ 0 := by
    intro hy
    exact na (py.scalar.symm.trans (by rw [hy,zero_pow (by positivity)]))
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ yn)] at z
  exact z

end
end PauliPeriod
