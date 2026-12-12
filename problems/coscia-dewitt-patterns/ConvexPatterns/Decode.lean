import ConvexPatterns.Boxes
import ConvexPatterns.Code

/-! Reconstruction and the finite coding bound. -/
namespace ConvexPatterns
open LocalConvex List
open scoped Classical
noncomputable section

variable {p q : List ℕ} {a b k n i j m c : ℕ}

def encode (k m b c : ℕ) (p : List ℕ) :=
  ((sample (entry p) 0 (m+1),sample (entry p) (m+c+1) m),
   sample (symbol k m b p) 0 c)

def codes (n k m b c : ℕ) :=
  (box n (m+1) ×ˢ box n m) ×ˢ
    ((range (room k m b c)).sublistsLen c).toFinset

theorem encode_mem (hp : IsPerm k n p) (hb : n ≤ (m+1)*b)
    (hn : m+c+1+m = n) : encode k m b c p ∈ codes n k m b c := by
  simp only [encode,codes,Finset.mem_product,mem_toFinset,mem_sublistsLen]
  refine ⟨⟨sample_box _ (fun i _ hi => entry_lt hp (by omega)),
     sample_box _ (fun i _ hi => entry_lt hp (by omega))⟩,?_,by simp [sample]⟩
  rw [range_eq_range']
  apply sample_strict
  · intro i _ hi
    have := symbol_bound hp hb hn.le (i:=i) (by omega)
    omega
  · intro i _ hi
    exact symbol_strict hp hb (by omega)

theorem encode_inj (hp : IsPerm k n p) (hq : IsPerm k n q) (hb : n ≤ (m+1)*b)
    (hn : m+c+1+m = n) (he : encode k m b c p = encode k m b c q) : p = q := by
  simp only [encode,Prod.mk.injEq] at he
  obtain ⟨⟨hl,hr⟩,hs⟩ := he
  have hc : ∀ i ≤ c, entry p (m+i) = entry q (m+i) := by
    intro i hi
    induction i with
    | zero => exact sample_inj hl (by omega) (by omega)
    | succ i ih =>
      exact symbol_inj hp hq hb (by omega) (sample_inj hs (by omega) (by omega)) (ih (by omega))
  apply ext_getElem (by rw [hp.length,hq.length])
  intro i hi hi'
  rw [← entry_eq hi,← entry_eq hi']
  rw [hp.length] at hi
  by_cases hm : i ≤ m
  · exact sample_inj hl (by omega) (by omega)
  by_cases hj : i ≤ m+c
  · simpa [Nat.add_sub_of_le (show m ≤ i by omega)] using hc (i-m) (by omega)
  exact sample_inj hr (by omega) (by omega)

theorem count_bound (k : ℕ) (hn : m+c+1+m = n) (hb : n ≤ (m+1)*b) :
    LocalConvex.count k n ≤ n^(2*m+1) * (room k m b c).choose c := by
  have hh : LocalConvex.count k n ≤ (codes n k m b c).card := by
    refine Finset.card_le_card_of_injOn (encode k m b c) ?_ ?_
    · exact fun p hp => encode_mem (LocalConvex.mem_permutations.mp hp) hb hn
    · exact fun p hp q hq he => encode_inj (LocalConvex.mem_permutations.mp hp)
        (LocalConvex.mem_permutations.mp hq) hb hn he
  apply hh.trans
  rw [codes,Finset.card_product,Finset.card_product,
    show 2*m+1 = m+1+m by omega,pow_add]
  refine Nat.mul_le_mul (Nat.mul_le_mul (card_box _ _) (card_box _ _)) ?_
  apply le_trans (toFinset_card_le _)
  rw [length_sublistsLen,length_range]

end
end ConvexPatterns
