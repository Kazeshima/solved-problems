import MirrorSchur.LowerTrace
import MirrorSchur.Interval

/-! Sharp first-order endpoints and the exact first-order range. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem one_mem (h : m ≤ n) : 1 ∈ values n m := by
  let I : Mat (Fin n) := 1
  have hi : integral I := by
    intro i j
    use if i = j then 1 else 0
    simp [I, Matrix.one_apply]
  have p := e_pos (l_pos (A := I) (B := I) (D := I) PosDef.one PosDef.one PosDef.one) h
  have eq : L I I I = R I I I := by
    have d : I + I + I = (3:ℂ) • I := by rw [show (3:ℂ) = 2+1 by norm_num, add_smul, two_smul, one_smul]
    have i2 : I^2 = I := one_pow _
    have i3 : I^3 = I := one_pow _
    rw [L, R, S, T, U, i3, i2, d, smul_pow, i3, smul_smul, ← add_smul,
      smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq I, i2, ← add_smul, smul_smul]
    norm_num
  refine ⟨I,I,I,PosDef.one,PosDef.one,PosDef.one,hi,hi,hi,p,?_⟩
  rw [← eq, div_self p.ne']

theorem trace_floor (h : 1 ≤ n) : IsGLB (values n 1) (5/7) := by
  constructor
  · rintro x ⟨a,b,d,ha,hb,hd,_,_,_,hp,rfl⟩
    exact (le_div_iff₀ hp).mpr (lower_trace_strict h ha hb hd).le
  intro u hu
  apply closure_minimal (t := Set.Ici u) (fun _ hx => hu hx) isClosed_Ici
  let I : Mat (Fin n) := 1
  have hi : isReal I := by
    intro i j
    by_cases h : i = j <;> simp [I, Matrix.one_apply, h]
  have hl : L I 0 0 = (14:ℂ) • I := by
    simp only [L, S, U, I, add_zero, one_pow, zero_pow (show 3 ≠ 0 by decide)]
    rw [show (1:Mat (Fin n)) + (6:ℂ) • (1:Mat (Fin n)) = (1+6:ℂ) • (1:Mat (Fin n)) by
      rw [add_smul, one_smul], smul_smul]
    norm_num
  have hr : R I 0 0 = (10:ℂ) • I := by
    simp only [R, S, T, I, add_zero, one_pow, zero_pow (show 2 ≠ 0 by decide), one_mul]
    rw [← two_smul ℂ, smul_smul]
    norm_num
  have p : 0 < e I 1 := e_pos PosDef.one h
  have hp : 0 < e (L I 0 0) 1 := by
    rw [hl, ← Complex.ofReal_ofNat (n := 14), e_smul]
    positivity
  have c := real_mem_closure PosSemidef.one PosSemidef.zero PosSemidef.zero hi real_zero real_zero hp
  rw [hl, hr, ← Complex.ofReal_ofNat (n := 14), ← Complex.ofReal_ofNat (n := 10), e_smul,
    e_smul, pow_one, pow_one, mul_div_mul_right _ _ p.ne'] at c
  norm_num at c ⊢
  exact c

theorem first_range (h : 1 ≤ n) : realValues n 1 = Set.Ioc (5/7) 1 := by
  ext x
  constructor
  · rintro ⟨A,B,D,a,b,d,_,_,_,hp,rfl⟩
    refine ⟨(lt_div_iff₀ hp).mpr (lower_trace_strict h a b d), ?_⟩
    rw [div_le_iff₀ hp, one_mul]
    exact order_one a.posSemidef b.posSemidef d.posSemidef
  intro hx
  obtain ⟨a,ha,ha'⟩ := (trace_floor h).exists_between hx.1
  exact between ha (one_mem h) h ⟨ha'.2.le,hx.2⟩

theorem first_closure (h : 1 ≤ n) : closure (values n 1) = Set.Icc (5/7) 1 := by
  have hh (x : ℝ) (hx : x ∈ values n 1) : x ≤ 1 := by
    obtain ⟨A,B,D,a,b,d,_,_,_,hp,rfl⟩ := hx
    rw [div_le_iff₀ hp, one_mul]
    exact order_one a.posSemidef b.posSemidef d.posSemidef
  refine Set.Subset.antisymm
    (closure_minimal (fun x hx => ⟨(trace_floor h).1 hx,hh x hx⟩) isClosed_Icc) ?_
  have hi : realValues n 1 ⊆ closure (values n 1) := by
    rintro x ⟨A,B,D,a,b,d,i,j,l,hp,rfl⟩
    exact real_mem_closure a.posSemidef b.posSemidef d.posSemidef i j l hp
  rw [first_range h] at hi
  rw [← closure_Ioc (by norm_num : (5:ℝ)/7 ≠ 1)]
  exact closure_minimal hi isClosed_closure

end
end MirrorSchur
