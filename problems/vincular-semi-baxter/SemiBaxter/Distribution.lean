import SemiBaxter.BlockCode
import SemiBaxter.PairCode
import SemiBaxter.StackWalk

/-! The refined counting polynomial for each of the four trees. -/

noncomputable section
namespace SemiBaxter
open Family Side

theorem layer_walk {α : Type} (F : α → List α) (size : α → ℕ) (n : ℕ) (x : α) :
    ((layer F x n).map (fun a => mon (size a))).sum = walk F size n x := by
  induction n generalizing x with
  | zero => simp [layer, walk]
  | succ n ih =>
    rw [layer_succ, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, walk]
    apply congrArg List.sum
    exact List.map_congr_left (fun i _ => ih i)

def score (f : Family) (w : Word) : ℕ := (tape f w).length

def distribution (f : Family) (s : Side) (n : ℕ) : Poly :=
  ((catalogue f s n).map (fun a => mon (score f a))).sum

theorem counted {α : Type} (F : α → List α) (size : α → ℕ) (encode : α → Bits)
    (x : α) (f : Family) (s : Side) (n : ℕ)
    (he : encode x = []) (hs : ∀ a, (encode a).length = size a)
    (hu : ∀ a, nextBits f (encode a) = (F a).map encode) :
    distribution f s n = walk F size n x := by
  have hc : (catalogue f s n).map (tape f) = (layer F x n).map encode := by
    rw [catalogue_track, ← he, layer_map F (nextBits f) encode hu]
  have hh := congrArg (List.map (fun b => mon b.length)) hc
  simp only [List.map_map, Function.comp_def, hs] at hh
  simp only [distribution, score, hh, layer_walk]

theorem distribution_A (s : Side) (n : ℕ) :
    distribution A s n = output n (C * e) := by
  rw [counted nextA sizeA encodeA (0,0) A s n rfl encodeA_length encodeA_step, pair_walk]

theorem distribution_B (s : Side) (n : ℕ) :
    distribution B s n = output n (C * e) := by
  rw [counted nextB mass encodeB [] B s n rfl encodeB_length encodeB_step, stack_walk]

theorem joint_distribution (f : Family) (s : Side) (n : ℕ) :
    distribution f s n = output n (C * e) := by
  cases f
  · exact distribution_A s n
  · exact distribution_B s n

end SemiBaxter
