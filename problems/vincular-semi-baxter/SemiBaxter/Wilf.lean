import SemiBaxter.Extensions

/-!
Theorems using only ordinary permutations, occurrences and legal gaps.
No assumptions on the size of the permutation.
-/

noncomputable section
namespace SemiBaxter
open Pattern

theorem weighted (p : Pattern) (n : ℕ) (g : ℕ → ℤ) :
    ∑ w ∈ avoiders p n, g (sites p n w) =
    Finsupp.linearCombination ℤ (fun i : ℕ => g (i + 1)) (output n (C * e)) := by
  rw [← joint_distribution (family p) (side p) n, distribution, map_list_sum,
    avoiders_eq, List.sum_toFinset _ ((catalogue_nodup _ _ _).map (orient_inj _)),
    List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply, sites_catalogue hw, mon, Finsupp.linearCombination_single,
    one_smul]

/-- Every integer-valued weight on the number of admissible extremal
insertions gives the same sum in all four classes. -/
theorem weight_equivalence (p q : Pattern) (n : ℕ) (g : ℕ → ℤ) :
    ∑ w ∈ avoiders p n, g (sites p n w) = ∑ w ∈ avoiders q n, g (sites q n w) :=
  (weighted p n g).trans (weighted q n g).symm

/-- Each fibre of the admissible-gap statistic has the same size. -/
theorem equidistribution (p q : Pattern) (n k : ℕ) :
    ((avoiders p n).filter (fun w => sites p n w = k)).card =
    ((avoiders q n).filter (fun w => sites q n w = k)).card := by
  have he := weight_equivalence p q n (fun i => if i = k then 1 else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at he
  exact_mod_cast he

theorem wilf (p q : Pattern) (n : ℕ) :
    (avoiders p n).card = (avoiders q n).card := by
  have he := weight_equivalence p q n (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  exact_mod_cast he

/-- Beaton and Britt, Conjecture 6.1(1), with the unique adjacency in
each of 2-14-3, 2-41-3, 14-2-3 and 3-2-14 as specified in Raw.lean. -/
theorem conjecture_6_1_1 (n : ℕ) :
    (avoiders p2143 n).card = (avoiders p2413 n).card ∧
    (avoiders p2413 n).card = (avoiders p1423 n).card ∧
    (avoiders p1423 n).card = (avoiders p3214 n).card :=
  ⟨wilf _ _ n,wilf _ _ n,wilf _ _ n⟩

end SemiBaxter
