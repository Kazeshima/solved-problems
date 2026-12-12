import Dyadic.Zones

namespace Sieve

theorem zone_cover {c : Bool} {k x y : ℤ} (h : (region c k).Has x y) :
    (∃ d : Dir, (strip c k d).Has x y) ∨ ∃ d : Dir, (child c k d).Has x y := by
  cases c <;> simp [region, whole, quarter, Box.Has] at h
  · by_cases lo : y < k
    · by_cases left : x < k-1
      · exact .inr ⟨.E, by simp only [child, chart, quarter, Box.Has]; omega⟩
      · by_cases bar : x = k-1
        · exact .inl ⟨.S, by simp only [strip, Box.Has]; omega⟩
        · by_cases edge : y = k-1
          · exact .inl ⟨.E, by simp only [strip, Box.Has]; omega⟩
          · exact .inr ⟨.S, by simp only [child, chart, quarter, Box.turn, Box.Has]; omega⟩
    · by_cases mid : y = k
      · by_cases west : x < k
        · exact .inl ⟨.W, by simp only [strip, Box.Has]; omega⟩
        · exact .inl ⟨.E, by simp only [strip, Box.Has]; omega⟩
      · by_cases left : x < k-1
        · exact .inr ⟨.W, by simp only [child, chart, quarter, Box.mirrorX, Box.move, Box.Has]; omega⟩
        · by_cases right : k < x
          · exact .inr ⟨.N, by simp only [child, chart, quarter, Box.move, Box.Has]; omega⟩
          · exact .inl ⟨.N, by simp only [strip, Box.Has]; omega⟩
  · by_cases lo : y < -1
    · by_cases left : x < -1
      · exact .inr ⟨.S, by simp only [child, chart, quarter, Box.mirrorX, Box.mirrorY, Box.Has]; omega⟩
      · by_cases right : 1 ≤ x
        · exact .inr ⟨.N, by simp only [child, chart, quarter, Box.mirrorY, Box.Has]; omega⟩
        · exact .inl ⟨.S, by simp only [strip, Box.Has]; omega⟩
    · by_cases hi : 1 ≤ y
      · by_cases left : x < -1
        · exact .inr ⟨.W, by simp only [child, chart, quarter, Box.mirrorX, Box.Has]; omega⟩
        · by_cases right : 1 ≤ x
          · exact .inr ⟨.E, by simp only [child, chart, quarter, Box.Has]; omega⟩
          · exact .inl ⟨.N, by simp only [strip, Box.Has]; omega⟩
      · by_cases left : x < 0
        · exact .inl ⟨.W, by simp only [strip, Box.Has]; omega⟩
        · exact .inl ⟨.E, by simp only [strip, Box.Has]; omega⟩

end Sieve
