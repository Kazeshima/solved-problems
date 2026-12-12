import SemiBaxter.Transfer

/-!
For the first two patterns read off the left-to-right minima in order
of decreasing value. For 14-2-3 use right-to-left maxima in order of
increasing value, for 3-2-14 use left-to-right maxima in that order.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Pattern

def distinguished (p : Pattern) (x : ℕ) (w : Word) : Prop :=
  match p with
  | p2143 | p2413 => ¬ ∃ y, y < x ∧ [y,x].Sublist w
  | p1423 => ¬ ∃ y, x < y ∧ [x,y].Sublist w
  | p3214 => ¬ ∃ y, x < y ∧ [y,x].Sublist w

def recordBits (p : Pattern) (n : ℕ) (w : Word) : Bits :=
  (source (family p) n).map (fun i => decide (distinguished p i w))

theorem record_orient (p : Pattern) (x : ℕ) (w : Word) :
    distinguished p x (orient p w) ↔ record (family p) x w := by
  cases p with
  | p2143 | p2413 | p1423 => rfl
  | p3214 =>
    constructor
    · rintro hn ⟨y,hy,hs⟩
      exact hn ⟨y,hy,by simpa [orient] using hs.reverse⟩
    · rintro hn ⟨y,hy,hs⟩
      exact hn ⟨y,hy,by simpa [orient] using hs.reverse⟩

theorem bits_orient (p : Pattern) (n : ℕ) (w : Word) :
    recordBits p n (orient p w) = stamp (family p) (source (family p) n) w := by
  unfold recordBits stamp
  apply List.map_congr_left
  intro i _
  by_cases h : record (family p) i w <;> simp [record_orient,h]

theorem record_weighted (p : Pattern) (n : ℕ) (b : Bits) (g : ℕ → ℤ) :
    ∑ w ∈ avoiders p n, (if recordBits p n w = b then g (sites p n w) else 0) =
    Finsupp.linearCombination ℤ (fun i : ℕ => g (i + 1)) (recordSeries n b 0) := by
  have he := subtotal_formula (source_sorted (family p) n) (side p) b 0
  rw [(source_perm _ n).length_eq, List.length_range'] at he
  rw [← he, subtotal, map_list_sum, avoiders_eq, List.sum_toFinset _
    ((catalogue_nodup _ _ _).map (orient_inj _)), List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply, bits_orient, sites_catalogue hw, piece]
  split
  · simp [predict,walk,score,mon]
  · simp

def refined (p : Pattern) (n : ℕ) (b : Bits) (k : ℕ) : Finset Word :=
  (avoiders p n).filter (fun w => recordBits p n w = b ∧ sites p n w = k)

/-- Joint equidistribution of the entire record indicator vector and
the number of gaps where a new extremum preserves avoidance. -/
theorem joint (p q : Pattern) (n : ℕ) (b : Bits) (k : ℕ) :
    (refined p n b k).card = (refined q n b k).card := by
  let g : ℕ → ℤ := fun i => if i = k then 1 else 0
  have h (u : Pattern) :
      ↑(refined u n b k).card =
      Finsupp.linearCombination ℤ (fun i : ℕ => g (i + 1)) (recordSeries n b 0) := by
    rw [← record_weighted u, refined, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : recordBits u n w = b <;> simp [g,h]
  exact_mod_cast (h p).trans (h q).symm

end SemiBaxter
