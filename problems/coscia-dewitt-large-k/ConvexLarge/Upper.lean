import ConvexLarge.Codes
import ConvexLarge.Sort
import ConvexLarge.Rounding
import ConvexPatterns.Central

/-! Upper estimate for the finite counts. -/
namespace ConvexLarge
open List LocalConvex

variable {m n k : ℕ}

theorem finite_upper (k : ℕ) (hm : 0 < m) (hn : 2 ≤ n) :
    LocalConvex.count k n ≤ n^2 * ((k/m+5)*n).choose n *
      (m.factorial^(n/m) * (n%m).factorial) := by
  let J := k/m+2
  let P := ↥(LocalConvex.permutations k n)
  have hp (p : P) := LocalConvex.mem_permutations.mp p.property
  have hg (p : P) := quotient_good hm (hp p).2
  have ex (p : P) : ∃ d, Encodes J n (p.val.map (· /m)) d := by
    refine Encodes.exists hn (by rw [length_map,(hp p).length]) (hg p) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (mem_range.mp ((hp p).1.mem_iff.mp hy))
  choose d hd using ex
  let f := fun p : P => (d p,binsOf m (hp p).1)
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨hc,hb⟩ := Prod.mk.inj he
    have hh := hd x
    rw [hc] at hh
    exact Subtype.ext (sort_injective _ _ (hh.unique (hd y) (hg x) (hg y)) hb)
  have hh := Fintype.card_le_of_injective f hi
  simp only [P,Fintype.card_prod,Fintype.card_fin,bins_card hm] at hh
  rw [Fintype.card_coe] at hh
  rw [sq,Nat.mul_assoc n n]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (cuts_card J n))))

theorem weighted_upper (k : ℕ) (hm : 0 < m) (hn : 2 ≤ n) :
    LocalConvex.count k n * ((k/m+4)^(k/m+4))^n ≤
      n^2 * ((k/m+5)^(k/m+5))^n * (m.factorial^(n/m)*m.factorial) := by
  have hu := finite_upper k hm hn
  apply le_trans (Nat.mul_le_mul_right _ hu)
  rw [Nat.mul_right_comm, Nat.mul_assoc (n^2),← pow_mul,← pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (ConvexPatterns.weighted_choose (by exact Nat.succ_pos _ : (1:ℕ) ≤ k/m+4) le_rfl))
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.mod_lt n hm).le))

end ConvexLarge
