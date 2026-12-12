import SparseWH.Thin

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-! One layer of |V| Fourier evaluations. -/

variable {V W : Type} [Fintype V] [Fintype W]

structure Light (V : Type) [Fintype V] where
  M : Mat V
  freq : V → V → ℕ
  symm : ∀ a b, M a b = M b a
  swap : ∀ a b, freq a b = freq b a
  gram : ∀ z, UnitPhase z → ∀ a c,
    ∑ b, (M a b * z^freq a b) * conj (M c b * z^freq c b) = pick (a=c)
  bound : ∀ a b, M a b ≠ 0 → freq a b < Fintype.card V
  weight : ∀ a b, M a b ≠ 0 → 2 * (M a b * conj (M a b)) = 1 + pick (a=b)
  inject : ∀ a b c e, M a b ≠ 0 → M c e ≠ 0 → freq a b = freq c e → Same a b c e
  sparse : Sparse 2 M

namespace Light

variable (P : Light V)

def table (hn : Fintype.card V ≠ 0) : Table V (Fin (Fintype.card V)) where
  entry i a b := P.M a b * (root (Fintype.card V)^i.val)^(P.freq a b)
  covers a b := P.M a b ≠ 0
  good i := ⟨fun a b => by rw [P.symm a b,P.swap a b],
    P.gram _ ((unitRoot hn).pow _)⟩
  coeff := by
    intro a b c d
    by_cases ha : P.M a b ≠ 0
    · by_cases hc : P.M c d ≠ 0
      · have hk (i : Fin (Fintype.card V)) :
            P.M a b * (root (Fintype.card V)^i.val)^(P.freq a b) *
              conj (P.M c d * (root (Fintype.card V)^i.val)^(P.freq c d)) =
            P.M a b * conj (P.M c d) * ((root (Fintype.card V)^i.val)^(P.freq a b) *
              conj ((root (Fintype.card V)^i.val)^(P.freq c d))) := by
          rw [map_mul,mul_mul_mul_comm]
        simp_rw [hk]
        rw [← mul_sum,harmonic (P.bound a b ha) (P.bound c d hc),pick_yes ha,mul_one]
        by_cases he : Same a b c d
        · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · rw [pick_yes rfl,mul_one,pair_self,← P.weight a b ha]
            ring
          rw [P.symm b a,P.swap b a,pick_yes rfl,mul_one,pair_swap,pair_self,← P.weight a b ha]
          ring
        rw [pair_zero he,pick_no (mt (P.inject a b c d ha hc) he)]
        ring
      have hh : ¬ Same a b c d := by
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact hc ha
        · rw [P.symm a b] at ha
          exact hc ha
      simp [not_ne_iff.mp hc,pair_zero hh]
    simp [not_ne_iff.mp ha]

theorem thin (hn : Fintype.card V ≠ 0) (i) : Sparse 2 ((P.table hn).entry i) := by
  intro a
  refine le_trans (width_mono ?_) (P.sparse a)
  intro b hb
  simp [table,hb]

def pull (e : W ≃ V) : Light W where
  M a b := P.M (e a) (e b)
  freq a b := P.freq (e a) (e b)
  symm _ _ := P.symm _ _
  swap _ _ := P.swap _ _
  gram := by
    intro z hz a c
    rw [e.sum_comp (fun b => (P.M (e a) b * z ^ P.freq (e a) b) *
      conj (P.M (e c) b * z ^ P.freq (e c) b)), P.gram z hz]
    simp
  bound := by
    intro a b h
    rw [Fintype.card_congr e]
    exact P.bound _ _ h
  weight := by
    intro a b h
    rw [P.weight _ _ h]
    simp
  inject := by
    intro a b c d ha hc he
    simpa [Same] using P.inject _ _ _ _ ha hc he
  sparse := by
    intro a
    change width (P.M (e a) ∘ e) ≤ 2
    rw [width_comp]
    exact P.sparse _

end Light

end SparseWH
