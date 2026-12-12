import ConvexPatterns.Short

/-! No internal local minimum for k at most two. A rising step excludes
all intermediate labels from a preceding context. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q l r : List ℕ} {a b k n m x : ℕ}

theorem left_small (hk : k ≤ 2) (h : IsPerm k n (l++a::b::r))
    (hab : a < b) (hx : x ∈ l) : x < a := by
  induction l using List.reverseRecOn generalizing a b r with
  | nil => simp at hx
  | append_singleton t z ih =>
    rw [List.append_assoc,singleton_append] at h
    have := h.2 t z a b r rfl
    have := triple_bounds h.1
    have hz : z < a := by omega
    obtain hx | hx := mem_append.mp hx
    · exact lt_trans (ih h hz hx) hz
    · simpa [mem_singleton.mp hx] using hz

theorem right_small (hk : k ≤ 2) (h : IsPerm k n (l++a::b::r))
    (hab : b < a) (hx : x ∈ r) : x < b := by
  have hh : IsPerm k n (r.reverse++b::a::l.reverse) := by
    simpa [reverse_append,List.append_assoc] using h.rev
  exact left_small hk hh hab (mem_reverse.mpr hx)

theorem no_middle {g : ℕ → ℕ} (hg : StrictMono g) (ht : g 1 < x) (hb : x < g 2)
    (q : List ℕ) : x ∉ q.map g := by
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  have := hg.lt_iff_lt.mp ht
  have := hg.lt_iff_lt.mp hb
  omega

end ConvexPatterns
