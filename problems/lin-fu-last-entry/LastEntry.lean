import LastEntry.Transport

/-!
Lin and Fu, Conjecture 4.3. We also retain two extra statistics on
the 110 side and reprove Proposition 3.4 by cutting at low entries.

* `perms` and `inversions` are the 23-1-4 and 110 classes of the
  companion formalization. See `mem_perms` and `mem_inversions`.
* `vinc` is the 12-0 class. See `mem_vinc` and `no120_spec`.
* `permLast n` subtracts the last letter from n. `invLast` reads it
  unchanged. Both statistics have value zero on the empty word.
-/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

theorem empty_classes : perms 0 = {[]} ∧ inversions 0 = {[]} ∧ vinc 0 = {[]} := by
  refine ⟨?_,?_,?_⟩ <;> ext w
  · rw [mem_perms,mem_singleton,List.range'_zero,List.perm_nil]
    exact ⟨And.left,fun h => ⟨h,by rw [h]; exact avoid_nil⟩⟩
  · rw [mem_inversions,mem_singleton,List.length_eq_zero_iff]
    exact ⟨And.left,fun h => ⟨h,by simp [h,PoweredCatalan.Inv,Bound,No110]⟩⟩
  · rw [mem_vinc,mem_singleton,List.length_eq_zero_iff]
    exact ⟨And.left,fun h => ⟨h,by simp [h,Bound,No120]⟩⟩

theorem full_transport (n : ℕ) (f : Test) :
    ∑ w ∈ vinc n, f (invLast w) (rmin w) (positive w) (w.count 0) =
    ∑ w ∈ inversions n, f (invLast w) (rmin w) (positive w) (w.count 0) := by
  cases n with
  | zero => rw [empty_classes.2.1,empty_classes.2.2]
  | succ n =>
    let g : Test := fun d j r k => f d j r (k+1)
    have he (w : Word) (hl : w.length = n+1) (hb : Bound 0 w) :
        stat g w = f (invLast w) (rmin w) (positive w) (w.count 0) := by
      have hh := first_zero (by intro h; simp [h] at hl) hb
      simp only [stat,g,height_succ hh,invLast]
    trans ∑ w ∈ vinc (n+1), stat g w
    · apply sum_congr rfl
      intro w hw
      obtain ⟨hl,hb,_⟩ := mem_vinc.mp hw
      exact (he w hl hb).symm
    rw [transport]
    apply sum_congr rfl
    intro w hw
    obtain ⟨hl,hb,_⟩ := mem_inversions.mp hw
    exact he w hl hb

/-- Lin and Fu, Proposition 3.4. -/
theorem proposition_3_4 (n : ℕ) (z : ℕ × ℕ × ℕ) :
    ((vinc n).filter (fun w => (invLast w,w.count 0,rmin w) = z)).card =
    ((inversions n).filter (fun w => (invLast w,w.count 0,rmin w) = z)).card := by
  have hh := full_transport n (fun d j _ k => if (d,k,j) = z then 1 else 0)
  rw [sum_boole,sum_boole] at hh
  exact Int.ofNat_inj.mp hh

/-- Retain all positive strict right-to-left minimum values. Every
nonempty inversion sequence has zero as a record as well. -/
theorem value_statistics (n : ℕ) (z : ℕ × ℕ × ℕ × Finset ℕ) :
    ((vinc n).filter (fun w => (invLast w,w.count 0,rmin w,positive w) = z)).card =
    ((inversions n).filter (fun w => (invLast w,w.count 0,rmin w,positive w) = z)).card := by
  have hh := full_transport n (fun d j r k => if (d,k,j,r) = z then 1 else 0)
  rw [sum_boole,sum_boole] at hh
  exact Int.ofNat_inj.mp hh

/-- Last entry together with the right record count, left minima
and ascents, for the pair of classes with a common history model. -/
theorem four_statistics (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ) :
    ((perms n).filter (fun w => (permLast n w,rmax w,lmin w,asc w) = z)).card =
    ((inversions n).filter (fun w =>
      (invLast w,rmin w,maxCount 0 w,rep w) = z)).card := by
  rcases z with ⟨m,j,l,i⟩
  cases n with
  | zero =>
    rw [empty_classes.1,empty_classes.2.1]
    simp [filter_singleton,permLast,invLast,rmax,records,rmin,lmin,asc,maxCount,rep]
  | succ n => exact four_counts n m j i l

/-- Lin and Fu, Conjecture 4.3, for the stated vincular class. -/
theorem conjecture_4_3 (n : ℕ) (z : ℕ × ℕ) :
    ((perms n).filter (fun w => (permLast n w,rmax w) = z)).card =
    ((vinc n).filter (fun w => (invLast w,rmin w) = z)).card := by
  have hh := full_transport n (fun d j _ _ => if (d,j) = z then 1 else 0)
  rw [sum_boole,sum_boole] at hh
  rw [Int.ofNat_inj.mp hh]
  rcases z with ⟨m,j⟩
  cases n with
  | zero =>
    rw [empty_classes.1,empty_classes.2.1]
    simp [filter_singleton,permLast,invLast,rmax,records,rmin]
  | succ n => exact two_counts n m j

end LastEntry
