import ConvexPatterns.Domino
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Prod

/-! Two elementary coding alphabets, arbitrary words and strictly
increasing words. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q : List ℕ} {a b k n i j m c : ℕ}

def box (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => ((Finset.range n) ×ˢ (box n m)).image (fun t => t.1 :: t.2)

theorem card_box (n m : ℕ) : (box n m).card ≤ n^m := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [box,pow_succ']
    apply le_trans Finset.card_image_le
    simp only [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_left n ih

theorem mem_box (hp : ∀ i ∈ p, i < n) : p ∈ box n p.length := by
  induction p with
  | nil => simp [box]
  | cons a t ih =>
    rw [length_cons,box]
    exact Finset.mem_image.mpr ⟨(a,t),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hp _ (by simp)),ih (fun _ hx => hp _ (by simp [hx]))⟩,rfl⟩

theorem sample_box (v : ℕ → ℕ) (h : ∀ i, a ≤ i → i < a+m → v i < n) :
    sample v a m ∈ box n m := by
  have hh : ∀ x ∈ sample v a m, x < n := by
    intro x hx
    obtain ⟨i,hi,hi',rfl⟩ := mem_sample.mp hx
    exact h i hi hi'
  simpa only [sample,length_map,length_range] using mem_box hh

theorem sample_inj {v w : ℕ → ℕ} (h : sample v a m = sample w a m)
    (hi : a ≤ i) (hi' : i < a+m) : v i = w i := by
  have ht := congrArg (fun l : List ℕ => l[i-a]?) h
  simp only [sample,getElem?_map,getElem?_eq_getElem
    (show i-a < (range m).length by rw [length_range]; omega),Option.map_some,
    getElem_range,Option.some.injEq, Nat.add_sub_of_le hi] at ht
  change some (v (a+(i-a))) = some (w (a+(i-a))) at ht
  simpa [Nat.add_sub_of_le hi] using ht

theorem sample_strict (v : ℕ → ℕ) (hv : ∀ i, a ≤ i → i < a+m → b ≤ v i ∧ v i < b+n)
    (hs : ∀ i, a ≤ i → i+1 < a+m → v i < v (i+1)) :
    sample v a m <+ range' b n := by
  induction m generalizing a b n with
  | zero => simp [sample]
  | succ m ih =>
    obtain ⟨hb,hn⟩ := hv a le_rfl (by omega)
    rw [sample_cons,show n = v a-b+(1+(b+n-(v a+1))) by omega,← range'_append_1,
      Nat.add_sub_of_le hb,Nat.one_add,range'_succ]
    refine Sublist.trans ?_ (sublist_append_right _ _)
    apply Sublist.cons₂
    apply ih
    · intro i hi hi'
      have hi'' : i < a+(m+1) := by omega
      refine ⟨?_,by have := (hv i (by omega) hi'').2; omega⟩
      induction i, hi using Nat.le_induction with
      | base => exact hs a le_rfl (by omega)
      | succ i hi ih =>
        exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (hs i (by omega) (by omega)))
    · intro i hi hi'
      exact hs i (by omega) (by omega)

end ConvexPatterns
