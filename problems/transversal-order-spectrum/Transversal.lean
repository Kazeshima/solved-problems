import Transversal.Seven
import Transversal.Eight
import Transversal.Nine
import Transversal.Census
import Transversal.High

namespace Transversal

/-- All 164 pairs in the asserted spectra are realized by exact two-dimensional
codes detecting every error on at most two qubits. -/
theorem achievable (n m : ℕ) (h : Spectrum n m) : Realized n m := by
  have hn : n = 7 ∨ n = 8 ∨ n = 9 := by
    rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  rcases hn with rfl | rfl | rfl
  · exact realizedSeven _ h
  · exact realizedEight _ h
  · exact realizedNine _ h

/-- Link the concrete lower bounds to the explicit, purely arithmetic
classification proved by the external enumeration and written argument. -/
theorem realized_iff_of_census {n : ℕ} (hn : 0 < n) (table : MatrixCensus n) (m : ℕ) :
    Realized n m ↔ Spectrum n m :=
  ⟨necessary_of_census hn table, achievable n m⟩

/-- Pairwise detection on a logical eigenbasis of arbitrary size gives
the same spectrum, with the same external arithmetic hypothesis. -/
theorem eigenbasis_iff_of_census {n : ℕ} (hn : 0 < n) (table : MatrixCensus n) (m : ℕ) :
    Eigenbasis n m ↔ Spectrum n m :=
  ⟨fun hm => hm.necessary hn table, fun h => (achievable n m h).eigenbasis⟩

end Transversal
