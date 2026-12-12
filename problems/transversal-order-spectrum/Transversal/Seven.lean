import Transversal.Certificates

/- Generated from data/seven.json by verification/catalogue.py.
The Lean kernel checks each sufficient condition. -/

namespace Transversal

set_option maxHeartbeats 1600000

def w7_10 : Certificate :=
  ⟨10, [0, 47, 55, 57, 79, 90, 92, 96],
   [3, 1, 4, 2, 3, 2, 2, 3], 22, [3, 3, 3, 6, 6, 5, 5]⟩

theorem w7_10_good : w7_10.Good 7 := by
  constructor <;> decide +kernel

def w7_11 : Certificate :=
  ⟨11, [0, 3, 5, 9, 62, 94, 110, 113],
   [2, 2, 2, 2, 3, 3, 3, 5], 112, [7, 4, 4, 4, 5, 5, 5]⟩

theorem w7_11_good : w7_11.Good 7 := by
  constructor <;> decide +kernel

def w7_12 : Certificate :=
  ⟨12, [0, 59, 61, 79, 87, 88, 99, 102],
   [5, 3, 4, 2, 2, 3, 1, 4], 62, [7, 7, 7, 9, 9, 4, 6]⟩

theorem w7_12_good : w7_12.Good 7 := by
  constructor <;> decide +kernel

def w7_13 : Certificate :=
  ⟨13, [0, 6, 5, 11, 60, 92, 108, 115],
   [2, 2, 2, 4, 3, 3, 3, 7], 119, [4, 4, 9, 5, 6, 6, 6]⟩

theorem w7_13_good : w7_13.Good 7 := by
  constructor <;> decide +kernel

def w7_14 : Certificate :=
  ⟨14, [0, 3, 5, 62, 94, 102, 105, 113],
   [3, 3, 3, 5, 5, 1, 4, 4], 24, [11, 3, 3, 9, 9, 4, 4]⟩

theorem w7_14_good : w7_14.Good 7 := by
  constructor <;> decide +kernel

def w7_15 : Certificate :=
  ⟨15, [0, 7, 11, 60, 92, 110, 109, 115],
   [5, 3, 3, 4, 4, 2, 2, 7], 25, [11, 11, 8, 8, 5, 9, 9]⟩

theorem w7_15_good : w7_15.Good 7 := by
  constructor <;> decide +kernel

def w7_16 : Certificate :=
  ⟨16, [0, 55, 58, 60, 79, 86, 89, 97],
   [5, 3, 4, 4, 6, 3, 2, 5], 109, [3, 6, 6, 9, 12, 5, 8]⟩

theorem w7_16_good : w7_16.Good 7 := by
  constructor <;> decide +kernel

def w7_17 : Certificate :=
  ⟨17, [0, 61, 62, 91, 92, 103, 104, 112],
   [9, 4, 4, 6, 2, 7, 1, 1], 17, [15, 15, 13, 9, 9, 5, 3]⟩

theorem w7_17_good : w7_17.Good 7 := by
  constructor <;> decide +kernel

def w7_18 : Certificate :=
  ⟨18, [0, 59, 60, 79, 86, 89, 101, 104],
   [7, 8, 3, 4, 6, 1, 5, 2], 85, [5, 10, 15, 2, 7, 12, 4]⟩

theorem w7_18_good : w7_18.Good 7 := by
  constructor <;> decide +kernel

def allSeven : List Certificate :=
  [w7_10,
   w7_11,
   w7_12,
   w7_13,
   w7_14,
   w7_15,
   w7_16,
   w7_17,
   w7_18]

theorem allSeven_good : ∀ c ∈ allSeven, c.Good 7 := by
  simp only [allSeven, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨w7_10_good,
    w7_11_good,
    w7_12_good,
    w7_13_good,
    w7_14_good,
    w7_15_good,
    w7_16_good,
    w7_17_good,
    w7_18_good⟩

theorem allSeven_cover : ∀ k : Fin 19, Spectrum 7 k.val →
    allSeven.any (fun c => decide (k.val ∣ c.modulus)) = true := by
  decide +kernel

theorem realizedSeven (m : ℕ) (hm : Spectrum 7 m) : Realized 7 m := by
  have bound : m < 19 := by
    simp [Spectrum] at hm
    omega
  exact certificate_cover allSeven allSeven_good (allSeven_cover ⟨m, bound⟩ hm)

end Transversal
