import StarCover.Explicit

/-!
Comparison of the first uniform-field Lee–Yang zero on covers of K₃,₄.

* `StarCover.balancing` is the purely scalar inequality.
* `StarCover.Ensemble.uniform_sign` transfers reduced response comparisons
  to a sign inequality for finite spin sums.
* `StarCover.K34.one_nonpos` includes the explicit edge permutations,
  the layer of star sums, and the base phase bounds.
* `StarCover.K34.strict` gives the strict first-zero comparison with the
  standard Ising inputs exposed as hypotheses. See the accompanying
  manuscript for the derivation of those inputs from Watanabe.
* `StarCover.K34.explicit_bound` obtains the sheet-independent upper bound
  using the fibre restoration theorem at a degree-three site.

No assumptions are installed as global axioms.
-/
