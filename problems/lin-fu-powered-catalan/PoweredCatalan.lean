import PoweredCatalan.Incompatible

/-!
Lin and Fu, Conjecture 4.2, and two stronger joint distributions.

* `perms n` consists of permutations of 1,...,n avoiding 23-1-4.
* `inversions n` consists of inversion sequences avoiding classical 110.
* `maxCount 0` counts entries equal to their zero-based index, while
  `maxEnd 1 0` is the last such position in one-based numbering (0 if none).
* `riseTop (n+1)` is the smallest top of an adjacent rise (n+1 if none).
* `early` consists of one plus each unrepeated strict right-to-left
  minimum value below the least missing value.

See `mem_perms` and `mem_inversions` for the membership equivalences.
-/

noncomputable section
namespace PoweredCatalan
open Finset

theorem count_views {A : Type} [DecidableEq A] (n : ℕ) (m : Bool)
    (test : View → A) (z : A) :
    ((perms n).filter (fun w => test (observe m (permView (n+1) w)) = z)).card =
    ((inversions n).filter (fun e => test (observe m (invView e)) = z)).card := by
  have hh := simultaneous n m (fun v => if test v = z then 1 else 0)
  rw [sum_boole,sum_boole] at hh
  exact Int.ofNat_inj.mp hh

/-- All four statistics in Lin and Fu's conjecture, with no restriction
on length, ascents or record numbers. -/
theorem conjecture_4_2 (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ) :
    ((perms n).filter (fun w => (rmin w, lmin w, rmax w, asc w) = z)).card =
    ((inversions n).filter (fun e =>
      (e.count 0, maxCount 0 e, rmin e, rep e) = z)).card :=
  count_views n false (fun v => (v.k, v.l, v.b, v.a)) z

/-- The first letter and the smallest ascent top can be retained as well. -/
theorem six_statistics (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ((perms n).filter (fun w =>
      (rmin w, lmin w, rmax w, asc w, w.headD 0, riseTop (n+1) w) = z)).card =
    ((inversions n).filter (fun e =>
      (e.count 0, maxCount 0 e, rmin e, rep e, maxEnd 1 0 e, mex e + 1) = z)).card :=
  count_views n false (fun v => (v.k, v.l, v.b, v.a, v.first, v.top)) z

/-- Dropping the first statistic allows a set-valued refinement. -/
theorem marked_statistics (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ) :
    ((perms n).filter (fun w =>
      (lmin w, rmax w, asc w, w.headD 0, riseTop (n+1) w,
        (records w).filter (· < riseTop (n+1) w)) = z)).card =
    ((inversions n).filter (fun e =>
      (maxCount 0 e, rmin e, rep e, maxEnd 1 0 e, mex e + 1, early e) = z)).card :=
  count_views n true (fun v => (v.l, v.b, v.a, v.first, v.top, v.bits)) z

end PoweredCatalan
