import FiniteCoupling.Momentum

/-! Exact contraction on a specified edge. No information about matrix
entries of the projected Hamiltonian is supplied. -/

noncomputable section
namespace FiniteCoupling.Momentum
open Module LinearMap

variable {V W I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {F : Clifford W (Free I J)} {w : I → J → ℝ}
  {E : W →ₗ[ℂ] V} {q : Op V} (h : Momentum F w E q)

def pair (a : I) (b : J) : Op W :=
  (2*(w a b:ℂ)) • (F.f (left a) * F.f (right b))

theorem matched (u : ∀ x, adjoint E (E x) = x) (a : I) (b : J) (k l : Free I J) :
    F.second (h.contraction a b) k l =
      F.second (pair (F := F) (w := w) a b) k l := by
  classical
  have isolated (x y : Free I J) (he : twice q (h.free x) (h.free y) = 0)
      (hp : F.second (pair (F := F) (w := w) a b) x y = 0) :
      F.second (h.contraction a b) x y =
        F.second (pair (F := F) (w := w) a b) x y := by
    rw [h.second,he,ac_swap,ac_zero,cut_zero,hp]
  have yes (i : I) (j : J) :
      F.second (h.contraction a b) (left i) (right j) =
        F.second (pair (F := F) (w := w) a b) (left i) (right j) := by
    rw [h.second,h.both,ac_neg,cut_neg,pair,F.pair_second]
    by_cases he : (a,b) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [h.strength]
      have hc (z : ℂ) : cut E (z • (1:Op V)) = z • (1:Op W) := by
        ext x
        simp [cut_apply,u]
      rw [hc]
      simp [left,right]
    · rw [h.partners _ _ _ _ he,cut_zero]
      have hs : ¬(a = i ∧ b = j) := fun h => he (Prod.ext h.1 h.2)
      simp [left,right,hs]
  rcases k with _|(i|j) <;> rcases l with _|(v|z)
  · apply isolated _ _ (h.empty _); simp [pair,F.pair_second,left,right]
  · apply isolated _ _ (h.empty _); simp [pair,F.pair_second,left,right]
  · apply isolated _ _ (h.empty _); simp [pair,F.pair_second,left,right]
  · rw [F.second_swap (h.contraction _ _),F.second_swap (pair _ _)]
    congr 1
    apply isolated _ _ (h.empty _); simp [pair,F.pair_second,left,right]
  · apply isolated _ _ (h.first _ _); simp [pair,F.pair_second,left,right]
  · exact yes i z
  · rw [F.second_swap (h.contraction _ _),F.second_swap (pair _ _)]
    congr 1
    apply isolated _ _ (h.empty _); simp [pair,F.pair_second,left,right]
  · rw [F.second_swap (h.contraction _ _),F.second_swap (pair _ _)]
    exact congrArg Neg.neg (yes v j)
  · apply isolated _ _ (h.other _ _); simp [pair,F.pair_second,left,right]

theorem contract (u : ∀ x, adjoint E (E x) = x) (a : I) (b : J) :
    h.contraction a b = (2*(w a b:ℂ)) • (F.f (left a) * F.f (right b)) := by
  refine F.charged_match (h.even a b) (F.pair_even _ _ _) (h.comm a b)
    (fun k => F.pair_comm _ _ k _) (h.matched u a b) h.residual h.unit
    (h.nontrivial b) (h.charged a b) ?_
  rw [map_smul,h.residual_mul,h.still,h.moves,mul_smul_comm,smul_comm]

def edges (u : ∀ x, adjoint E (E x) = x) : Edges F w E q where
  toCubic := h.toCubic
  contract := h.contract u

end FiniteCoupling.Momentum
