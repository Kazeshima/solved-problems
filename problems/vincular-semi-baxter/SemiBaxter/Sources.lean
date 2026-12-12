import SemiBaxter.Permutations

/-! Standard alphabets and transport of the generating tree. -/

noncomputable section
namespace SemiBaxter
open Family Side

def source (f : Family) (n : ℕ) : Word :=
  match f with
  | A => (List.range' 1 n).reverse
  | B => List.range' 1 n

theorem source_sorted (f : Family) (n : ℕ) : SortedFor f (source f n) := by
  cases f with
  | A => exact List.pairwise_reverse.mpr (List.pairwise_lt_range' 1)
  | B => exact (List.pairwise_lt_range' 1)

theorem source_perm (f : Family) (n : ℕ) : (source f n).Perm (List.range' 1 n) := by
  cases f with
  | A => exact List.reverse_perm _
  | B => exact .refl _

def catalogue (f : Family) (s : Side) (n : ℕ) := grow f s (source f n)

theorem catalogue_mem {f : Family} {s : Side} {n : ℕ} {w : Word} :
    w ∈ catalogue f s n ↔ w.Perm (List.range' 1 n) ∧ Avoid f s w := by
  rw [catalogue, grow_mem (source_sorted f n)]
  exact and_congr_left' ⟨fun h => h.trans (source_perm f n),
    fun h => h.trans (source_perm f n).symm⟩

theorem catalogue_nodup (f : Family) (s : Side) (n : ℕ) : (catalogue f s n).Nodup :=
  grow_nodup s (source_sorted f n)

theorem catalogue_track (f : Family) (s : Side) (n : ℕ) :
    (catalogue f s n).map (tape f) = layer (nextBits f) [] n := by
  rw [catalogue, grow_layer s (source_sorted f n), (source_perm f n).length_eq,
    List.length_range']

variable {α β : Type}

theorem layer_map (F : α → List α) (G : β → List β) (E : α → β)
    (h : ∀ a, G (E a) = (F a).map E) (x : α) (n : ℕ) :
    layer G (E x) n = (layer F x n).map E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ih, layer, List.flatMap_map, List.map_flatMap]
    exact flatMap_eq _ (fun a _ => h a)

theorem layer_succ (F : α → List α) (n : ℕ) (x : α) :
    layer F x (n + 1) = (F x).flatMap (fun a => layer F a n) := by
  induction n with
  | zero => simp [layer]
  | succ n ih => rw [layer, ih, List.flatMap_assoc]; rfl

end SemiBaxter
