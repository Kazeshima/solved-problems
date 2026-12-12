import SemiBaxter.Records

/-! Transfer for each exact word of record indicators. -/

noncomputable section
namespace SemiBaxter
open Classical Family Side

def piece (f : Family) (a : Word) (b : Bits) (d : ℕ) (v : Word) : Poly :=
  if stamp f a v = b then predict f d v else 0

def subtotal (f : Family) (s : Side) (a : Word) (b : Bits) (d : ℕ) : Poly :=
  ((grow f s a).map (piece f a b d)).sum

def branch (bit : Bool) (d : ℕ) (x y : Poly) : Poly :=
  if bit then J d x else y - J d x

variable {f : Family} {s : Side} {a w : Word} {z : ℕ}

theorem piece_true (hs : SortedFor f a) (hz : Extreme f z a)
    (hw : w.Perm a) (s : Side) (b : Bits) (d : ℕ) :
    ((children f s z w).map (piece f (z :: a) (true :: b) d)).sum =
      J d (piece f a b 0 w) := by
  have he := hz.perm hw
  have hd := hw.symm.nodup hs.nodup
  have hm := boundary_mem f s z w
  rw [← List.sum_toFinset _ (children_nodup he s)]
  rw [Finset.sum_eq_single_of_mem (boundary f z w) (List.mem_toFinset.mpr hm)]
  · rw [piece, stamp_child hz hw hm, piece, boundary_future hd he d]
    by_cases h : stamp f a w = b <;> simp [h]
  · intro v hv hne
    rw [piece, stamp_child hz hw (List.mem_toFinset.mp hv)]
    simp [hne]

theorem piece_both (hz : Extreme f z a) (hw : w.Perm a) (s : Side)
    (b : Bits) (d : ℕ) (v : Word) (hv : v ∈ children f s z w) :
    piece f (z :: a) (false :: b) d v + piece f (z :: a) (true :: b) d v =
    if stamp f a w = b then predict f d v else 0 := by
  rw [piece,piece,stamp_child hz hw hv]
  by_cases he : v = boundary f z w <;> by_cases hh : stamp f a w = b <;> simp [he,hh]

theorem piece_split (hs : SortedFor f a) (hz : Extreme f z a)
    (hw : w.Perm a) (s : Side) (bit : Bool) (b : Bits) (d : ℕ) :
    ((children f s z w).map (piece f (z :: a) (bit :: b) d)).sum =
      branch bit d (piece f a b 0 w) (piece f a b (d+1) w) := by
  cases bit with
  | true => exact piece_true hs hz hw s b d
  | false =>
    rw [branch, if_neg (by decide), eq_sub_iff_add_eq, ← piece_true hs hz hw s]
    have hn := children_nodup (hz.perm hw) s
    rw [← List.sum_toFinset _ hn, ← List.sum_toFinset _ hn, ← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ (children f s z w).toFinset,
            if stamp f a w = b then predict f d v else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          exact piece_both hz hw s b d v (List.mem_toFinset.mp hv)
      _ = _ := by
          rw [piece]
          by_cases h : stamp f a w = b
          · simp only [if_pos h, List.sum_toFinset _ hn]
            exact predict_sum (hw.symm.nodup hs.nodup) (hz.perm hw) s d
          · simp [h]

end SemiBaxter
