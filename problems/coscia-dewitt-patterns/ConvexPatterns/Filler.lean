import ConvexPatterns.Domino

/-! A strictly increasing list of gaps at most four is 3-convex.
The unused labels have this form because they include every 2 mod 4. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q l : List ℕ} {a b k n e f : ℕ}

theorem between_adjacent (h : Pairwise (· < ·) (l ++ a :: b :: p))
    {c : ℕ} (h₁ : a < c) (h₂ : c < b) : c ∉ l ++ a :: b :: p := by
  obtain ⟨_,hs,hh⟩ := pairwise_append.mp h
  simp only [mem_append,mem_cons]
  rintro (hc | rfl | rfl | hc)
  · have := hh c hc a (by simp)
    omega
  · omega
  · omega
  · have := (pairwise_cons.mp (pairwise_cons.mp hs).2).1 c hc
    omega

theorem short_gaps (h : Pairwise (· < ·) (l ++ a :: b :: p))
    (hf : ∀ c < b, c % 4 = 2 → c ∈ l ++ a :: b :: p) : a < b ∧ b ≤ a+4 := by
  have ha := (pairwise_cons.mp (pairwise_append.mp h).2.1).1 b (by simp)
  refine ⟨ha,?_⟩
  by_contra! hh
  let c := (a+2)/4 * 4 + 2
  have ht : a < c ∧ c < b ∧ c % 4 = 2 := by unfold c; omega
  exact between_adjacent h ht.1 ht.2.1 (hf c ht.2.1 ht.2.2)

def fill (n : ℕ) (p : List ℕ) :=
  (range n).filter (fun x => decide (x ∉ p))

theorem mem_fill : a ∈ fill n p ↔ a < n ∧ a ∉ p := by simp [fill]

theorem fill_increasing (n : ℕ) (p : List ℕ) : Pairwise (· < ·) (fill n p) :=
  pairwise_lt_range.filter _

theorem fill_good (h : ∀ c ∈ p, c%4 ≠ 2) (n : ℕ) : Good 3 (fill n p) := by
  intro l a b c r he
  have hx := fill_increasing n p
  have hc : c < n := ((mem_fill (p:=p) (a:=c) (n:=n)).mp (by rw [he]; simp)).1
  rw [he] at hx
  have hab := (pairwise_cons.mp (pairwise_append.mp hx).2.1).1 b (by simp)
  rw [show l ++ a::b::c::r = (l++[a]) ++ b::c::r by simp] at hx
  have hg := short_gaps hx (fun z hz h' => by
    rw [append_assoc, singleton_append,← he,mem_fill]
    exact ⟨hz.trans hc,fun hm => h z hm h'⟩)
  omega

theorem fill_attach (h : ∀ c ∈ p, c%4 ≠ 2) (hn : 3 ≤ n) (hm : n ∉ p)
    (hq : Good 3 (e::f::q)) (he : e ≤ n) (hf : n+f ≤ 2*e+3) :
    Good 3 (fill (n+1) p ++ e::f::q) := by
  have hz : 2 ∈ fill n p := mem_fill.mpr ⟨by omega,fun he => h 2 he rfl⟩
  have heq : fill (n+1) p = fill n p ++ [n] := by simp [fill,range_succ,hm]
  obtain ⟨l,c,hc⟩ : ∃ l c, fill n p = l++[c] := by
    cases hv : (fill n p).reverse with
    | nil =>
      have : fill n p = [] := by simpa using congrArg List.reverse hv
      simp [this] at hz
    | cons c t => exact ⟨t.reverse,c,by simpa using congrArg List.reverse hv⟩
  have hlt : c < n := ((mem_fill (p:=p) (a:=c) (n:=n)).mp (by rw [hc]; simp)).1
  rw [hc,append_assoc] at heq
  have hh := fill_good h (n+1)
  rw [heq] at hh ⊢
  exact good_join hh hq (by omega) hf

theorem fill_perm (h : p.Nodup) (hh : ∀ a ∈ p, a < n) :
    (fill n p ++ p) ~ range n := by
  have hf : (fill n p).Nodup := (fill_increasing n p).imp (fun h => h.ne)
  have hd : List.Disjoint (fill n p) p := fun _ h' => (mem_fill.mp h').2
  apply (perm_ext_iff_of_nodup (nodup_append.mpr ⟨hf,h,hd⟩) nodup_range).mpr
  intro a
  rw [mem_append,mem_fill,mem_range]
  by_cases ha : a ∈ p
  · simp [ha,hh a ha]
  · simp [ha]

end ConvexPatterns
