import Finch.Frame

namespace Finch

/-- The two signs of each coordinate vector in dimension d. -/
def coordinates (d : ℕ) : Frame (Fin d) (Fin d) where
  vector j i := if i = j then 1 else 0
  binary := by intros; split <;> simp
  inject := by
    intro j k h
    have hh := congrFun h j
    by_contra hn
    simp [hn] at hh
  odd := by intro j; simp

def cubic (d : ℕ) := (coordinates d).lattice

theorem cubic_degree (d : ℕ) : (cubic d).dirs.ncard = 2*d := by
  rw [cubic,Frame.degree,Fintype.card_fin]

theorem cubic_formula (d : ℕ) (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    2*d*mass (2*d-1) n = (2*d-1)*(cubic d).count n+1 := by
  have hh := (cubic d).digital (q := 2*d-1) (by rw [cubic_degree]; omega) hn
  rwa [show 2*d-1+1 = 2*d by omega] at hh

def extra : Option (Fin 3) → Fin 3 → ℤ
  | none => fun _ => 1
  | some j => (coordinates 3).vector j

theorem extra_sum (j : Fin 3) : (∑ i, extra (some j) i) = 1 := by
  simp [extra,coordinates]

/-- Three axes and one body diagonal give eight directions in dimension three. -/
def body : Frame (Fin 3) (Option (Fin 3)) where
  vector := extra
  binary := by
    rintro (_|j) i
    · exact .inr rfl
    · exact (coordinates 3).binary _ _
  inject := by
    rintro (_|j) (_|k) h
    · rfl
    · have hh := congrArg (fun v => ∑ i, v i) h
      simp only [extra_sum] at hh
      norm_num [extra] at hh
    · have hh := congrArg (fun v => ∑ i, v i) h
      simp only [extra_sum] at hh
      norm_num [extra] at hh
    · exact congrArg some ((coordinates 3).inject h)
  odd := by
    rintro (_|j)
    · norm_num [extra]
    · exact (coordinates 3).odd j

theorem twisted_count (n : ℕ) : body.lattice.count n = (cubic 4).count n := by
  apply Lattice.same_degree
  rw [Frame.degree,cubic_degree]
  decide

end Finch
