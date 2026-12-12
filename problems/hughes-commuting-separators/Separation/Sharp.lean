import Separation.Word

/-!
# Sharpness and the exceptional exponent

When neither end commutes with T, one observed collapse determines
all other powers, even in unrelated contexts. Splitting a power into
two noncommuting pieces realizes every desired exceptional exponent.
-/

namespace Hughes.Separation
variable {α : Type} {x y T L R A B : List α} {i j : Nat}

theorem unique_power (ht : 0 < T.length) (hx : x++T≠T++x) (hy : y++T≠T++y)
    (hi : 0<i) (hj : 0<j)
    (h₁ : Insert 1 (x++y) (L++copies T i++R) (L++(x++copies T i++y)++R))
    (h₂ : Insert 1 (x++y) (A++copies T j++B) (A++(x++copies T j++y)++B)) :
    i=j := by
  by_cases h : i=j
  · exact h
  by_cases h' : i<j
  · have hh := two_powers (j:=j-i) (A:=A) (B:=B) ht hi (by omega) h₁
      (by rwa [Nat.add_sub_of_le (by omega : i≤j)])
    exact False.elim (hh.elim hx hy)
  have hh := two_powers (j:=i-j) (A:=L) (B:=R) ht hj (by omega) h₂
    (by rwa [Nat.add_sub_of_le (by omega : j≤i)])
  exact False.elim (hh.elim hx hy)

theorem other_exponents (ht : 0 < T.length) (hx : x++T≠T++x) (hy : y++T≠T++y)
    (hi : 0<i) (hj : 0<j) (hne : i≠j)
    (h : Insert 1 (x++y) (L++copies T i++R) (L++(x++copies T i++y)++R)) (A B : List α) :
    Exact 2 (x++y) (A++copies T j++B) (A++(x++copies T j++y)++B) := by
  apply exact_two
  · simpa only [List.append_assoc] using two A (copies T j) B x y
  · exact fun h' => hne (unique_power ht hx hy hi hj h h')

theorem split_power (ht : 0 < T.length) (hx : x++T≠T++x) (hy : y++T≠T++y)
    (hi : 0<i) (hj : 0<j) (he : x++y=copies T i) (A B : List α) :
    Insert 1 (x++y) (A++copies T j++B) (A++(x++copies T j++y)++B) ↔ i=j := by
  have hh : Insert 1 (x++y) (A++copies T i++B) (A++(x++copies T i++y)++B) := by
    simpa only [←he,List.append_assoc] using one (A++x) (y++B) (x++y)
  exact ⟨unique_power ht hx hy hi hj hh,fun h => h ▸ hh⟩

end Hughes.Separation
