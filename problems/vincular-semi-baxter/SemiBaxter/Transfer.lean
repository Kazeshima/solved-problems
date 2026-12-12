import SemiBaxter.Pieces

/-!
The bit sequence recursion uses only J and the response at the empty
word. In particular it uses neither the family nor the orientation.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Side

theorem subtotal_step {f : Family} {a : Word} {z : ℕ} (hs : SortedFor f a)
    (hz : Extreme f z a) (s : Side) (bit : Bool) (b : Bits) (d : ℕ) :
    subtotal f s (z :: a) (bit :: b) d =
      branch bit d (subtotal f s a b 0) (subtotal f s a b (d+1)) := by
  have hn := grow_nodup s hs
  unfold subtotal
  rw [grow, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_toFinset _ hn, ← List.sum_toFinset _ hn, ← List.sum_toFinset _ hn]
  have hb : ∀ F G : Word → Poly, branch bit d
      (∑ w ∈ (grow f s a).toFinset, F w) (∑ w ∈ (grow f s a).toFinset, G w) =
        ∑ w ∈ (grow f s a).toFinset, branch bit d (F w) (G w) := by
    intro F G
    cases bit <;> simp [branch,map_sum,Finset.sum_sub_distrib]
  rw [hb]
  apply Finset.sum_congr rfl
  intro w hw
  exact piece_split hs hz ((grow_mem hs).mp (List.mem_toFinset.mp hw)).1 s bit b d

theorem empty_future (f : Family) (d : ℕ) :
    predict f d [] = output d (C * e) := by
  cases f with
  | A =>
    change walk (nextBits A) List.length d (encodeA (0,0)) = _
    rw [walk_code nextA sizeA encodeA _ _ _ encodeA_length encodeA_step, pair_walk]
  | B =>
    change walk (nextBits B) List.length d (encodeB []) = _
    rw [walk_code nextB mass encodeB _ _ _ encodeB_length encodeB_step, stack_walk]

def recordSeries : ℕ → Bits → ℕ → Poly
  | 0, [], d => output d (C * e)
  | 0, _ :: _, _ => 0
  | _ + 1, [], _ => 0
  | n + 1, bit :: b, d =>
      branch bit d (recordSeries n b 0) (recordSeries n b (d+1))

theorem subtotal_formula {f : Family} {a : Word} (ha : SortedFor f a) (s : Side)
    (b : Bits) (d : ℕ) : subtotal f s a b d = recordSeries a.length b d := by
  induction a generalizing b d with
  | nil =>
    cases b <;> simp [subtotal,grow,piece,stamp,recordSeries,empty_future]
  | cons z a ih =>
    obtain ⟨hz,hs⟩ := SortedFor.step.mp ha
    cases b with
    | nil =>
      have he : piece f (z :: a) [] d = fun _ => 0 := by
        funext v
        simp [piece,stamp]
      simp [subtotal,he,recordSeries]
    | cons bit b =>
      rw [subtotal_step hs hz, ih hs, ih hs, List.length_cons, recordSeries]

end SemiBaxter
