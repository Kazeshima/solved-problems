import ConvexLarge.Padding
import ConvexLarge.Rounding

/-! Count distinct lifts of a family of balanced words. -/
namespace ConvexLarge
open List LocalConvex
open scoped Classical

variable {m n J k : ℕ} {I : Type} [Fintype I]

theorem lift_count (hm : 0 < m) (hk : m*(J+2) ≤ k+2)
    (out : I → List ℕ) (hin : Function.Injective out)
    (ho : ∀ i, Word J (n/m) m (out i)) :
    Fintype.card I * m.factorial^(n/m) ≤ LocalConvex.count k n := by
  let W := fun i => out i ++ replicate (n%m) (n/m)
  have ex (t : I × Bins m n) :
      ∃ p : ↥(LocalConvex.permutations k n), p.val.map (· /m)=W t.1 ∧
        binsOf m (LocalConvex.mem_permutations.mp p.property).1=t.2 := by
    obtain ⟨p,hp,he,hb⟩ := ((ho t.1).histogram hm).lift t.2
    have hg : Good k p := lift_good hm hk (by rw [he]; exact (ho _).pad _)
    exact ⟨⟨p,LocalConvex.mem_permutations.mpr ⟨hp,hg⟩⟩,he,hb⟩
  choose f hf hb using ex
  have hi : Function.Injective f := by
    intro x y he
    apply Prod.ext
    · have hh : W x.1=W y.1 := by rw [← hf x,← hf y,he]
      exact hin (append_cancel_right hh)
    rw [← hb x,← hb y,he]
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,bins_card hm,Fintype.card_coe] at hc
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))) hc

end ConvexLarge
