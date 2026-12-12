import SemiBaxter.Sources
import SemiBaxter.Walks

/-!
Between two marks only unmarked entries occur. Store a block of k
unmarked entries followed by one mark as the number k.
-/

namespace SemiBaxter
open Family
open List (replicate)

def encodeB : Stack → Bits
  | [] => []
  | k :: s => replicate k false ++ true :: encodeB s

theorem encodeB_length (s : Stack) : (encodeB s).length = mass s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp only [encodeB, mass, List.length_append, List.length_cons, List.length_replicate, ih]
    omega

theorem keep_last (p q : Bits) :
    keep (p ++ true :: q) = replicate (p.length + 1) false ++ keep q := by
  induction p with
  | nil => simp [keep]
  | cons x p ih =>
    rw [List.cons_append, keep, if_pos (by simp), List.singleton_append, ih,
      List.length_cons, List.replicate_succ (n := p.length + 1), List.cons_append]

theorem keep_add_false (p : Bits) : keep (p ++ [false]) = keep p := by
  induction p with
  | nil => simp [keep]
  | cons x p ih =>
    rw [List.cons_append, keep, keep, ih]
    simp

theorem cuts_block (p r : Bits) (k : ℕ) :
    gaps (fun a b => [update B a b]) p (replicate k false ++ true :: r) =
    ((List.range (k+1)).reverse.map fun i =>
      keep p ++ true :: (replicate i false ++ true :: r)) ++
    gaps (fun a b => [update B a b]) (p ++ (replicate k false ++ [true])) r := by
  induction k generalizing p with
  | zero => simp [gaps, update, show List.range 1 = [0] from rfl]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, gaps, ih, List.range_succ (n := k + 1),
      List.reverse_append]
    simp [keep_add_false,update,List.replicate_succ]

theorem cuts_B (p : Bits) (hp : keep p = replicate p.length false) (s : Stack) :
    gaps (fun a b => [update B a b]) p (encodeB s) = (picks p.length s).map encodeB := by
  induction s generalizing p with
  | nil => simp [gaps,picks,encodeB,update,hp]
  | cons k s ih =>
    have hk : keep (p ++ (replicate k false ++ [true])) =
        replicate (p ++ (replicate k false ++ [true])).length false := by
      rw [← List.append_assoc, keep_last (p ++ replicate k false) []]
      simp [keep,Nat.add_assoc]
    rw [encodeB, cuts_block, ih _ hk, hp, picks]
    simp [Function.comp_def, encodeB]

theorem encodeB_step (s : Stack) : nextBits B (encodeB s) = (nextB s).map encodeB :=
  cuts_B [] rfl s

end SemiBaxter
