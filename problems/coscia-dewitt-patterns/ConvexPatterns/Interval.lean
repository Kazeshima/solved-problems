import ConvexPatterns.Low

/-! The two smallest ranks pin down the crucial gap between images. -/
namespace ConvexPatterns
open LocalConvex List

variable {a k n : ℕ} {l r p q : List ℕ} {g : ℕ → ℕ}

theorem gap (hk : k ≤ 2) (hg : StrictMono g)
    (hp : IsPerm k n (l ++ p.map g ++ r))
    (h₁ : ∃ t, p=1::2::t) (h₂ : ∃ t, p=t++[3,0]) :
    g 2 = g 1 + 1 := by
  have ht : g 1 < g 2 := hg (by decide)
  by_contra hn
  have h₃ : g 1 + 1 < g 2 := by omega
  have hx : g 1 + 1 ∈ l ++ p.map g ++ r := by
    apply hp.1.mem_iff.mpr
    apply mem_range.mpr
    have := mem_range.mp (hp.1.mem_iff.mp
      (show g 2 ∈ l ++ p.map g ++ r by obtain ⟨t,he⟩ := h₁; simp [he]))
    omega
  obtain h | h := mem_append.mp hx
  · obtain h | h := mem_append.mp h
    · obtain ⟨t,he⟩ := h₁
      simp only [he,map_cons,List.append_assoc,cons_append] at hp
      have := left_small hk hp ht h
      omega
    · exact no_middle hg (Nat.lt_succ_self _) h₃ p h
  · obtain ⟨t,he⟩ := h₂
    have hh : IsPerm k n (l++t.map g++g 3::g 0::r) := by
      simpa [he] using hp
    have := right_small hk hh (hg (by decide)) h
    have : g 0 < g 1 := hg (by decide)
    omega

theorem flanked (hk : k ≤ 2) (h₁ : ∃ t, p=1::2::(k+4)::t)
    (h₂ : ∃ t, p=t++[3,0]) : ¬Realized k p := by
  rintro ⟨n,q,hq,g,l,r,hg,rfl⟩
  obtain ⟨t,he⟩ := h₁
  have := gap hk hg hq ⟨_,he⟩ h₂
  have hh := hq.2 l (g 1) (g 2) (g (k+4)) (t.map g ++ r) (by simp [he])
  have hs := slope_lower (g:=fun j => g (2+j)) (fun _ _ h => hg (Nat.add_lt_add_left h 2)) (k+2)
  rw [show 2+(k+2)=k+4 by omega, Nat.add_zero] at hs
  omega

end ConvexPatterns
