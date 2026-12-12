import SemiBaxter.Sources
import SemiBaxter.Walks

/-!
The active-letter list for the first two patterns is a string of h
marked entries followed by k unmarked ones. The formulas below also
prove preservation of this form at every step from the empty word.
-/

namespace SemiBaxter
open Family
open List (replicate)

def encodeA (s : Pair) : Bits := replicate s.1 true ++ replicate s.2 false

theorem encodeA_length (s : Pair) : (encodeA s).length = sizeA s := by
  simp [encodeA,sizeA]

theorem cuts_false (p : Bits) (k : ℕ) :
    gaps (fun a b => [update A a b]) p (replicate k false) =
    (List.range (k + 1)).reverse.map (fun j => encodeA (p.count true + 1, j)) := by
  induction k generalizing p with
  | zero => simp [gaps,update,encodeA,show List.range 1 = [0] from rfl]
  | succ k ih =>
    rw [List.replicate_succ, gaps, ih, List.range_succ (n := k + 1), List.reverse_append]
    simp [update,encodeA, List.count_append]

theorem cuts_true (p : Bits) (h k : ℕ) :
    gaps (fun a b => [update A a b]) p (replicate h true ++ replicate k false) =
      ((List.range h).map fun i => encodeA (p.count true + i + 1,k + (h - i))) ++
      ((List.range (k + 1)).reverse.map fun i => encodeA (p.count true + h + 1,i)) := by
  induction h generalizing p with
  | zero => simp [cuts_false]
  | succ h ih =>
    rw [List.replicate_succ, List.cons_append, gaps, ih, List.range_succ_eq_map (n := h)]
    simp only [List.map_cons, List.map_map, List.singleton_append, List.cons_append,
      List.count_append, List.count_cons_self, List.count_nil, Function.comp_def,
      Nat.add_zero, Nat.sub_zero]
    have eq1 : ∀ i, p.count true + 1 + i = p.count true + i.succ := by
      intro i
      omega
    have eq2 : ∀ i, h.succ - i.succ = h - i := by intro i; omega
    simp only [eq1, eq2]
    have he : update A p (true :: (replicate h true ++ replicate k false)) =
        encodeA (p.count true + 1, k + h.succ) := by
      simp only [update, encodeA, List.length_cons, List.length_append, List.length_replicate]
      rw [show h + k + 1 = k + h.succ by omega]
    rw [he, List.nil_append]

theorem encodeA_step (s : Pair) :
    nextBits A (encodeA s) = (nextA s).map encodeA := by
  rcases s with ⟨h,k⟩
  simp only [nextBits, encodeA, nextA, cuts_true, List.map_append, List.map_map,
    Function.comp_def, List.count_nil, Nat.zero_add]

end SemiBaxter
