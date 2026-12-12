import ConvexPatterns.Short

/-! Testing minimality under consecutive pattern containment. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q l r s u : List ℕ} {a b k n m : ℕ}

def Fits (k : ℕ) (p : List ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (n : ℕ) (l r : List ℕ),
    (∀ x ∈ p, ∀ y ∈ p, x < y → g x < g y) ∧ IsPerm k n (l ++ p.map g ++ r)

def Minimal (k : ℕ) (p : List ℕ) : Prop :=
  ¬Realized k p ∧ ∀ n q, q ~ range n → n < p.length → Consecutive q p → Realized k q

theorem extend_ranks (g : ℕ → ℕ) (h : ∀ i, i+1 < n → g i < g (i+1)) :
    ∃ G : ℕ → ℕ, StrictMono G ∧ ∀ i < n, G i = g i := by
  let G := fun i => if i < n then g i else g (n-1)+i+1
  refine ⟨G,strictMono_nat_of_lt_succ ?_,fun i hi => if_pos hi⟩
  intro i
  unfold G
  split_ifs with h₁ h₂ h₂
  · exact h i h₂
  · rw [show n-1 = i by omega]
    omega
  · omega
  · omega

theorem Fits.realize (h : Fits k p) (hq : q ~ range n) (hc : Consecutive q p) :
    Realized k q := by
  obtain ⟨g,m,l,r,hg,hp⟩ := h
  obtain ⟨f,u,v,hf,rfl⟩ := hc
  have hh : ∀ i < n, f i ∈ u ++ q.map f ++ v := by
    intro i hi
    exact mem_append.mpr (.inl (mem_append.mpr (.inr (mem_map.mpr
      ⟨i,hq.mem_iff.mpr (mem_range.mpr hi),rfl⟩))))
  obtain ⟨G,hG,hg'⟩ := extend_ranks (n:=n) (g ∘ f)
    (fun i hi => hg _ (hh i (by omega)) _ (hh (i+1) hi) (hf (by omega)))
  have he : q.map G = q.map (g ∘ f) :=
    map_congr_left (fun i hi => hg' i (mem_range.mp (hq.mem_iff.mp hi)))
  refine ⟨_,_,hp,G,l++u.map g,v.map g++r,hG,?_⟩
  simp only [map_append,map_map,he,List.append_assoc]

theorem minimal_of_ends (h : ¬ Realized k p)
    (h₁ : p = a :: s) (h₂ : p = u ++ [b])
    (hs : Fits k s) (hu : Fits k u) : Minimal k p := by
  refine ⟨h,?_⟩
  rintro n q hq hn ⟨g,l,r,hg,e⟩
  have hl := hq.length_eq
  rw [length_range] at hl
  cases l with
  | cons c t =>
    have he := h₁.symm.trans e
    exact hs.realize hq ⟨g,t,r,hg,(cons.inj he).2⟩
  | nil =>
    simp only [nil_append] at e
    cases hr : r.reverse with
    | nil =>
      have hz : r = [] := by simpa using congrArg List.reverse hr
      rw [e,hz,append_nil,length_map] at hn
      omega
    | cons c t =>
      have hr' : r = t.reverse ++ [c] := by simpa using congrArg List.reverse hr
      have he := h₂.symm.trans e
      rw [hr',← List.append_assoc] at he
      have ht : u.length = (q.map g ++ t.reverse).length := by
        have := congrArg List.length he
        simp only [length_append,length_singleton] at this
        rw [length_append]
        omega
      exact hu.realize hq ⟨g,[],t.reverse,hg,append_inj_left he ht⟩

end ConvexPatterns
