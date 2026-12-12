import ConvexPatterns.Blocks
import ConvexPatterns.Filler

/-! Classical permutation patterns in 3-convex permutations. -/
namespace ConvexPatterns
open LocalConvex List

/-- A classical occurrence selects, in order, labels whose relative
order agrees with the pattern. A strictly increasing function on the
ranks records the selected labels. -/
def Occurs (p q : List ℕ) : Prop :=
  ∃ g : ℕ → ℕ, StrictMono g ∧ p.map g <+ q

def host (r : ℕ) (p : List ℕ) :=
  let v := p.flatMap (valley r)
  fill (size r) v ++ v

variable {p q : List ℕ} {r k : ℕ}

theorem host_order (p : List ℕ) (r : ℕ) : Occurs p (host r p) := by
  refine ⟨floorAt r,floor_mono r,?_⟩
  let v := p.flatMap (valley r)
  have he : v <+ fill (size r) v ++ v :=
    (nil_sublist (fill (size r) v)).append (Sublist.refl v)
  exact (valleys_order p r).trans he

theorem host_perm (h : p ~ range r) : host r p ~ range (size r) := by
  have hp : ∀ t ∈ p, t < r := fun t ht => mem_range.mp (h.mem_iff.mp ht)
  apply fill_perm (valleys_nodup hp (h.nodup_iff.mpr nodup_range))
  intro x hx
  have := valleys_bound hp hx
  omega

theorem host_good (h : p ~ range r) : Good 3 (host r p) := by
  have hp : ∀ t ∈ p, t < r := fun t ht => mem_range.mp (h.mem_iff.mp ht)
  have hg : ∀ x ∈ p.flatMap (valley r), x%4 ≠ 2 := fun _ hx => (valleys_bound hp hx).2
  unfold host
  by_cases hn : p = []
  · subst p
    simpa using fill_good hg (size r)
  obtain ⟨e,f,c,d,hs,hh,_,hl,hu,_,_⟩ := valleys_band hp hn
  have hn' : 16 ≤ size r := (stride_ge _).trans (Nat.le_add_left _ _)
  have hm : size r-1 ∉ p.flatMap (valley r) := by
    intro hx
    have := (valleys_bound hp hx).1
    omega
  obtain ⟨q,hq⟩ := hs.left
  have he : e ≤ size r-1 := by omega
  have hf : size r-1+f ≤ 2*e+3 := by unfold size at *; omega
  have ht := hs.good
  rw [hq] at hg hm ht ⊢
  have hx := fill_attach hg (by omega : 3 ≤ size r-1) hm ht he hf
  rwa [show size r-1+1 = size r by omega] at hx

theorem universal (hk : 3 ≤ k) (h : p ~ range r) :
    IsPerm k (size r) (host r p) ∧ Occurs p (host r p) := by
  refine ⟨⟨host_perm h,?_⟩,host_order _ _⟩
  intro l a b c s hc
  have := host_good h l a b c s hc
  omega

theorem no_classical_obstruction (hk : 3 ≤ k) (h : p ~ range r) :
    ∃ n q, IsPerm k n q ∧ Occurs p q := ⟨_,_,universal hk h⟩

theorem size_formula (r : ℕ) : size r = 256*r^3 + 576*r^2 + 336*r + 16 := by
  unfold size band width stride
  ring

end ConvexPatterns
