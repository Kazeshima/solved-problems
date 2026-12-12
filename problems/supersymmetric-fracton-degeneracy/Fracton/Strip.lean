import Fracton.Operators

/-!
Projecting out a direction of the one-particle space. On an odd operator x
anticommuting with the chosen creator c, the diagonal part with respect to the
unoccupied and occupied sectors is dcx − cxd. This operation preserves odd
products, and deleting the off-diagonal part cannot decrease the homology count.
-/

noncomputable section
namespace Fracton.Mode

variable {V : Type} [AddCommGroup V] [Module ℂ V] (m : Mode V) {x y z : Op V}

@[simp] theorem cdc (v : V) : m.c (m.d (m.c v)) = m.c v := by
  have h := m.dc (m.c v)
  simpa [m.cc] using h

@[simp] theorem dcd (v : V) : m.d (m.c (m.d v)) = m.d v := by
  have h := m.dc (m.d v)
  simpa [m.dd] using h

def strip : Op V →ₗ[ℂ] Op V where
  toFun := fun x => m.d * m.c * x - m.c * x * m.d
  map_add' := by
    intro x y
    simp [mul_add,add_mul]
    abel
  map_smul' := by
    intro c x
    ext v
    simp [Module.End.mul_apply,smul_sub]

theorem strip_apply (x : Op V) (v : V) :
    m.strip x v = m.d (m.c (x v)) - m.c (x (m.d v)) := rfl

theorem strip_formula (x : Op V) (v : V) :
    m.strip x v = x v - m.c (m.d (x v) + x (m.d v)) := by
  rw [m.strip_apply,map_add]
  conv_rhs => lhs; rw [← m.dc (x v)]
  abel

theorem strip_fix (h : Anti x m.d) : m.strip x = x := by
  apply LinearMap.ext
  intro v
  rw [m.strip_formula,h.symm]
  simp

@[simp] theorem strip_self : m.strip m.c = 0 := by
  apply LinearMap.ext
  intro v
  simp [strip_apply,m.cc]

theorem strip_pair {t : ℂ} (h : ∀ v, m.d (x v) + x (m.d v) = t • v) :
    m.strip x = x - t • m.c := by
  apply LinearMap.ext
  intro v
  rw [strip_formula,h]
  simp

private theorem left_zero (h : Anti x m.c) (v : V) : m.c (x (m.c v)) = 0 := by
  rw [h,map_neg,m.cc,neg_zero]

private theorem left_same (h : Anti x m.c) (v : V) :
    m.c (x (m.d (m.c v))) = m.c (x v) := by
  have e := congrArg (fun w => m.c (x w)) (m.dc v)
  dsimp only at e
  rwa [map_add,map_add,left_zero m h,add_zero] at e

theorem strip_avoids (h : Anti x m.c) : m.Avoids (m.strip x) := by
  constructor
  · intro v
    rw [strip_apply,strip_apply,m.left_zero h,m.left_same h,map_zero,zero_sub,
      map_sub,m.cdc,m.cc,sub_zero]
  · intro v
    simp [strip_apply,m.dd]

private theorem strip_two (h : Anti x m.c) (y : Op V) (v : V) :
    m.strip x (m.strip y v) = m.d (m.c (x (y v))) + m.c (x (y (m.d v))) := by
  rw [strip_apply,strip_apply,map_sub,map_sub,m.left_same h,m.left_zero h,sub_zero,
    map_sub,m.dd,zero_sub,map_neg,map_neg,m.left_same h,sub_neg_eq_add]

theorem strip_triple (hx : Anti x m.c) (hy : Anti y m.c) :
    m.strip (x*y*z) = m.strip x * m.strip y * m.strip z := by
  apply LinearMap.ext
  intro v
  change _ = m.strip x (m.strip y (m.strip z v))
  rw [m.strip_two hx,m.strip_apply z,map_sub,map_sub,map_sub]
  have e (w : V) : m.c (x (y w)) = x (y (m.c w)) := by
    rw [hx.symm,hy.symm,map_neg,neg_neg]
  simp [strip_apply,Module.End.mul_apply,e,m.cc,m.dd,sub_eq_add_neg]

theorem strip_count [FiniteDimensional ℂ V] (h : Anti x m.c) : count x ≤ count (m.strip x) := by
  have h₁ (v : V) : m.c ((x-m.strip x) v) = 0 := by
    rw [LinearMap.sub_apply,map_sub,m.strip_apply,map_sub,m.cdc,m.cc,sub_zero,sub_self]
  have h₂ (v : V) : (x-m.strip x) (m.c v) = 0 := by
    rw [LinearMap.sub_apply,h,(m.strip_avoids h).c]
    have e := h₁ v
    rw [LinearMap.sub_apply,map_sub,sub_eq_zero] at e
    rw [e,sub_self]
  simpa using m.prune (m.strip_avoids h) h₁ h₂

end Fracton.Mode
