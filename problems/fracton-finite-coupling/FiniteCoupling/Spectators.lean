import FiniteCoupling.Quartet

/-! Spectator modes. The full Hamiltonian is a direct sum of copies
of the active one. It suffices to give a linear intertwining equivalence. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

structure Spectators (Q : Op H) (q : Op V) (s : ℕ) where
  blocks : H ≃ₗ[ℂ] (Fin (2^s) → V)
  act : ∀ x i, blocks (ham Q x) i = ham q (blocks x i)

namespace Spectators
variable {Q : Op H} {q : Op V} {s : ℕ} (u : Spectators Q q s) {d : ℕ} {e : ℝ}

theorem mem (x : H) :
    x ∈ Level (ham Q) e ↔ ∀ i, u.blocks x i ∈ Level (ham q) e := by
  constructor
  · intro hx i
    rw [mem_level,← u.act,mem_level.mp hx,map_smul,Pi.smul_apply]
  · intro hx
    apply mem_level.mpr
    apply u.blocks.injective
    funext i
    rw [u.act,map_smul,Pi.smul_apply,mem_level.mp (hx i)]

def equiv (e : ℝ) :
    Level (ham Q) e ≃ₗ[ℂ] (Fin (2^s) → Level (ham q) e) where
  toFun x i := ⟨u.blocks x.val i,(u.mem _).mp x.property i⟩
  invFun v := ⟨u.blocks.symm (fun i => (v i).val), (u.mem _).mpr (by
    intro i
    rw [u.blocks.apply_symm_apply]
    exact (v i).property)⟩
  left_inv x := Subtype.ext (u.blocks.symm_apply_apply _)
  right_inv v := by
    funext i
    apply Subtype.ext
    exact congrFun (u.blocks.apply_symm_apply _) i
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact congrFun (u.blocks.map_add x.val y.val) i
  map_smul' t x := by
    funext i
    apply Subtype.ext
    exact congrFun (u.blocks.map_smul t x.val) i

include u

theorem dimension (e : ℝ) :
    finrank ℂ (Level (ham Q) e) = 2^s * finrank ℂ (Level (ham q) e) := by
  rw [(u.equiv e).finrank_eq,Module.finrank_pi_fintype]
  simp

theorem transfer (h : Ground q e d) : Ground Q e (2^s*d) := by
  refine ⟨by rw [u.dimension,h.1],?_⟩
  intro F x hx hf
  have hn : u.blocks x ≠ 0 := by
    intro h
    exact hx (u.blocks.injective (h.trans u.blocks.map_zero.symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact h.2 F _ hi ((u.mem _).mp hf i)

end Spectators
end FiniteCoupling
