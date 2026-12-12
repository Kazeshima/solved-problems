import PoweredCatalan.Repetitions
import PoweredCatalan.Boundary

/-! The first missing value on an inversion sequence. -/

namespace PoweredCatalan
open Op
variable {w : Word} {s : Trace} {o : Op} {x n M d : ℕ}

theorem some_gap (w : Word) : ∃ d : ℕ, d ∉ w :=
  ⟨high w + 1,fun h => (Nat.lt_irrefl _) (le_high h)⟩

noncomputable def mex (w : Word) := Nat.find (some_gap w)

theorem mex_exact (hd : d ∉ w) (hb : ∀ i < d, i ∈ w) : mex w = d := by
  apply le_antisymm (Nat.find_min' (some_gap w) hd)
  apply le_of_not_gt
  exact fun h => Nat.find_spec (some_gap w) (hb _ h)

theorem mex_with_one (h : 1 ∈ mask w) (hz : 0 ∈ down w) :
    mex (0::w) = mex (down w) + 1 := by
  have hh : mex (down w) ∉ down w := Nat.find_spec (some_gap (down w))
  have hp : 0 < mex (down w) := Nat.pos_of_ne_zero fun he => hh (by rw [he]; exact hz)
  apply mex_exact
  · intro hm
    exact hh ((mem_down hp).mpr ((List.mem_cons.mp hm).resolve_left (by omega)))
  · intro i hi
    cases i with
    | zero => exact .head _
    | succ i =>
      cases i with
      | zero => exact .tail _ (mem_mask_one.mp h)
      | succ i =>
        apply List.Mem.tail
        apply (mem_down (Nat.succ_pos i)).mp
        by_contra hn
        have hle : mex (down w) ≤ i+1 := Nat.find_min' (some_gap _) hn
        omega

theorem mex_no_one (h : 1 ∉ mask w) : mex (0::w) = 1 := by
  apply mex_exact
  · simp [mt mem_mask_one.mpr h]
  · intro i hi
    rw [show i = 0 by omega]
    exact .head _

theorem unroll_mex (hs : Walk 1 s) (ha : labels s = List.range' x n) :
    stop (x+n) s + 1 = x + mex (unroll s) := by
  induction n generalizing x s with
  | zero =>
    have hh : s = [] := by simpa [labels] using ha
    subst s
    rw [stop,unroll,mex_no_one (by simp [mask])]
  | succ n ih =>
    rw [List.range'_succ] at ha
    cases s with
    | nil => simp at ha
    | cons z s =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons.injEq] at ha
      obtain ⟨rfl,he⟩ := ha
      rw [Walk] at hs
      have hh := ih hs.1 he
      obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
      have hn : 0 ∈ down (suffix s o) := by rw [hd]; exact unroll_has_zero _
      have h1 : 1 ∈ mask (suffix s o) ↔ o ≠ leaf := by rw [hm,ones_stencil]
      change stop (y+(n+1)) ((y,o)::s) + 1 = y + mex (0::suffix s o)
      rw [stop,show y+(n+1) = y+1+n by omega]
      by_cases hl : o = leaf
      · rw [if_pos hl,mex_no_one (fun h => h1.mp h hl)]
        omega
      · rw [if_neg hl,mex_with_one (h1.mpr hl) hn,hd]
        omega

theorem range_alphabet (hx : 0 < x) (h : x+n ≤ M) :
    Alphabet M (List.range' x n) := by
  refine ⟨List.pairwise_lt_range' 1,?_⟩
  intro i hi
  have he := List.mem_range'_1.mp hi
  omega

end PoweredCatalan
