import StarCover.SixInputs
import StarCover.Phases

/-!
Comparison in terms of actual Ising partition functions. The external
hypotheses are listed explicitly. For a connected cover with two or more
sheets they follow from monotonicity on the first region, strict entry
after lowering some angle, and inversion-freeness on six vertices.
-/

namespace StarCover
noncomputable section
namespace K34
open Real Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Parameters) (D : Wiring ι)

structure Inputs (P : Parameters) (D : Wiring ι) (θ : ℝ) (d : ι) : Prop where
  i : (reduced P base θ ()).Input (reduced P D θ) d θ (edge P.p P.q P.r)
  j : (reduced P base θ ()).next.Input (fun i => (reduced P D θ i).next)
    d θ (edge P.q P.r P.p)
  k : (reduced P base θ ()).next.next.Input (fun i => (reduced P D θ i).next.next)
    d θ (edge P.r P.p P.q)

variable {P D} {θ : ℝ} {d : ι}

theorem Inputs.six (h : Inputs P D θ d) (ht : 0 ≤ θ) (hlt : θ < π/2) :
    (reduced P base θ ()).Six (reduced P D θ d) P.p P.q P.r θ :=
  ⟨h.i.law ht hlt,h.j.law ht hlt,h.k.law ht hlt,
    fun x => (reduced_bounds P x ht hlt).1,fun x => (reduced_bounds P x ht hlt).2.1,
    fun x => (reduced_bounds P x ht hlt).2.2⟩

/-- At the base zero the one-copy partition function is nonpositive
as soon as the six-site response hypotheses hold. -/
theorem one_nonpos (ht : 0 ≤ θ) (hlt : θ < π/2)
    (hz : uniform P base θ = 0) (h : Inputs P D θ d) :
    atOne P D θ d ≤ 0 := by
  rw [base_eq] at hz
  rw [one_eq]
  exact Ensemble.uniform_sign (h.six ht hlt) P.hp P.hq P.hr ht hlt
    (fun x => load_bounds P x ht) hz

def First (f : ℝ → ℝ) (x : ℝ) := 0 < x ∧ f x = 0 ∧ ∀ y ∈ Ioo (0:ℝ) x, 0 < f y

/-- An implication version of the strict first-zero theorem. The
hypotheses `enter` and `six` only ask for the indicated consequences
of the cited results when no earlier zero has yet been found. -/
theorem strict {τ : ℝ} (hb : First (uniform P base) θ) (hh : First (uniform P D) τ)
    (hlt : θ < π/2) (d : ι)
    (enter : (∀ y ∈ Ioo (0:ℝ) θ, 0 < uniform P D y) → 0 < atOne P D θ d)
    (six : (∀ y ∈ Ioo (0:ℝ) θ, 0 < uniform P D y) → Inputs P D θ d) :
    τ < θ := by
  by_contra! h
  have hn : ∀ y ∈ Ioo (0:ℝ) θ, 0 < uniform P D y :=
    fun y hy => hh.2.2 y ⟨hy.1,hy.2.trans_le h⟩
  exact (enter hn).not_le (one_nonpos hb.1.le hlt hb.2.1 (six hn))

end K34
end
end StarCover
