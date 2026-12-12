import ConvexPatterns.Lift
import Mathlib.Data.Finset.Prod

/-! A multiplication inequality for the lower bound. -/
namespace ConvexPatterns
open LocalConvex List
open scoped Classical
noncomputable section

variable {p q l r : List ℕ} {a b k n h : ℕ}

def firstLow (h : ℕ) (p : List ℕ) := ∀ x s, p=x::s → x<h

def ready (k h n : ℕ) := ((range n).permutations.toFinset).filter
    (fun p => Good k (0::p) ∧ firstLow h p)

theorem mem_ready : p ∈ ready k h n ↔ p ~ range n ∧ Good k (0::p) ∧ firstLow h p := by
  simp [ready,List.mem_permutations]

theorem ready_le (k h n : ℕ) : (ready k h n).card ≤ LocalConvex.count k n := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hl,hh,_⟩ := mem_ready.mp hp
  exact LocalConvex.mem_permutations.mpr ⟨hl,hh.tail⟩

theorem short_ready (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (hn : n ≤ h) (hp : p ~ range n) :
    p ∈ ready k h n := by
  have hb : ∀ x ∈ 0::p, x < h := by
    intro x hx
    obtain hx | hx := mem_cons.mp hx
    · omega
    · have := mem_range.mp (hp.mem_iff.mp hx)
      omega
  apply mem_ready.mpr
  refine ⟨hp,?_,?_⟩
  · intro l a b c r he
    have := hb a (by rw [he]; simp)
    have := hb c (by rw [he]; simp)
    omega
  · rintro x s rfl
    exact hb x (by simp)

theorem prepend_ready (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (hp : p ~ range h)
    (hq : q ∈ ready k h n) : p++h::shift (h+1) q ∈ ready k h (h+1+n) := by
  obtain ⟨hq,hg,hf⟩ := mem_ready.mp hq
  have hb : ∀ x ∈ p, x < h := fun _ hx => mem_range.mp (hp.mem_iff.mp hx)
  apply mem_ready.mpr
  refine ⟨?_,?_,?_⟩
  · rw [show h+1+n=h+(1+n) by omega,range_eq_range',← range'_append_1,
      Nat.zero_add,Nat.one_add,range'_succ,← range_eq_range']
    exact hp.append (.cons _ (shift_perm _ hq))
  · apply prefix_bound hk hh hb
    · have ht := (shift_good (h+1) k _).mpr hg
      rw [shift_cons,Nat.add_zero] at ht
      exact good_lower_first ht (by omega)
    · intro x s he
      cases q with
      | nil => simp [shift] at he
      | cons y q =>
        have := hf y q rfl
        rw [shift_cons] at he
        have := (cons.inj he).1
        omega
  · intro x s he
    cases p with
    | nil =>
      have := hp.length_eq
      simp only [length_nil,length_range] at this
      omega
    | cons y p =>
      have := hb y (by simp)
      have := (cons.inj he).1
      omega

theorem ready_mul (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (n : ℕ) :
    h.factorial * (ready k h n).card ≤ (ready k h (h+1+n)).card := by
  have he : (range h).permutations.toFinset.card = h.factorial := by
    rw [toFinset_card_of_nodup (nodup_permutations _ nodup_range),length_permutations,length_range]
  rw [← he,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => t.1++h::shift (h+1) t.2)
  · rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    exact prepend_ready hh hk (List.mem_permutations.mp (mem_toFinset.mp hp)) hq
  · rintro ⟨p,q⟩ ht ⟨u,v⟩ ht' he
    have hlen : p.length = u.length := by
      have hp := List.mem_permutations.mp (mem_toFinset.mp (Finset.mem_product.mp ht).1)
      have hu := List.mem_permutations.mp (mem_toFinset.mp (Finset.mem_product.mp ht').1)
      exact hp.length_eq.trans hu.length_eq.symm
    exact Prod.ext (append_inj_left he hlen)
      (shift_inj (cons.inj (append_inj_right he hlen)).2)

end
end ConvexPatterns
