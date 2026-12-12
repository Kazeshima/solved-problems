import PoweredCatalan.Eligible

/-! Counting a prescribed distinguished unary operation by deletion.
No condition is imposed on the other distinguished operations. -/

namespace PoweredCatalan
open Finset

abbrev Weigh := ℕ → ℕ → ℕ → Finset ℕ → ℤ

def sample (M c : ℕ) (a : Word) (f : Weigh) (w : Trace) : ℤ :=
  f (threshold M c w)
    (adds w + if c = 0 then 0 else nonempty a)
    (ticks w + if c = 0 then nonempty a else 0)
    (marks M c w)

def expect (M c : ℕ) (a : Word) (f : Weigh) : ℤ :=
  ∑ w ∈ starts c a, sample M c a f w

def point (x : ℕ) (f : Weigh) : Weigh := fun d l b m =>
  if x ∈ m then f d l b m else 0

def recover (x : ℕ) (r : Word) (f : Weigh) : Weigh := fun d l b m =>
  if r ≠ [] ∧ x < d then f d l (b+1) (insert x m) else 0

variable {M c x : ℕ} {a p r : Word} {w s t : Trace}

theorem plant_remove (ha : Alphabet M (p ++ x::r))
    (hw : w ∈ starts c (p++x::r)) (hm : x ∈ marks M c w) :
    removeAt p.length w ∈ starts c (p++r) ∧ r ≠ [] ∧
    x < threshold M c (removeAt p.length w) ∧
    splice c x p.length (removeAt p.length w) = w := by
  obtain ⟨t,s,ht,hs,hh,rfl⟩ := mark_plant ha hw hm
  rw [remove_plant c x ht,split_splice c x ht]
  have h := (flags_mem.mp hm).1
  have he := plant_threshold hh M c x t
  exact ⟨(plant_mode (width_pos (.inr hh)) ht hs).mp hw,
    fun h => hh (List.length_eq_zero_iff.mp (len_lab (hs.trans h))),by omega,rfl⟩

theorem rose (h : w ∈ starts c (p++r)) (hr : r ≠ []) (hx : x < threshold M c w) :
    splice c x p.length w ∈ starts c (p++x::r) ∧
    x ∈ marks M c (splice c x p.length w) ∧
    removeAt p.length (splice c x p.length w) = w := by
  obtain ⟨t,s,rfl,ht,hs⟩ := split_lab (mem_starts.mp h).1
  have hh : s ≠ [] := fun he => hr (hs.symm.trans (he ▸ rfl))
  rw [split_splice c x ht,remove_plant c x ht,(plant_marks hh t hx).2]
  exact ⟨(plant_mode (width_pos (.inr hh)) ht hs).mpr h,mem_insert_self _ _,rfl⟩

theorem rose_eval (h : w ∈ starts c (p++r)) (hr : r ≠ []) (hx : x < threshold M c w)
    (f : Weigh) :
    sample M c (p++r) (recover x r f) w =
      sample M c (p++x::r) f (splice c x p.length w) := by
  obtain ⟨t,s,rfl,ht,hs⟩ := split_lab (mem_starts.mp h).1
  have hh : s ≠ [] := fun he => hr (hs.symm.trans (he ▸ rfl))
  obtain ⟨he,hf⟩ := plant_marks hh t hx
  obtain ⟨hl,hb,_⟩ := plant_scores M c x t s
  rw [split_splice c x ht,sample,sample,recover,if_pos ⟨hr,hx⟩,he,hf,hl,hb]
  have hn : nonempty (p++r) = nonempty (p++x::r) := by simp [nonempty,hr]
  rw [hn, Nat.add_right_comm (ticks (t++s)) 1]

theorem marked_sum (ha : Alphabet M (p ++ x::r)) (c : ℕ) (f : Weigh) :
    expect M c (p++x::r) (point x f) = expect M c (p++r) (recover x r f) := by
  let h₁ := (starts c (p++x::r)).filter fun w => x ∈ marks M c w
  let h₂ := (starts c (p++r)).filter fun w => r ≠ [] ∧ x < threshold M c w
  have ht : ∑ w ∈ h₂, sample M c (p++r) (recover x r f) w =
      ∑ w ∈ h₁, sample M c (p++x::r) f w := by
    apply sum_nbij' (splice c x p.length) (removeAt p.length)
    · intro w hw
      obtain ⟨h,hr,hx⟩ := mem_filter.mp hw
      obtain ⟨h1,h2,_⟩ := rose h hr hx
      exact mem_filter.mpr ⟨h1,h2⟩
    · intro w hw
      obtain ⟨h,hm⟩ := mem_filter.mp hw
      obtain ⟨h1,h2,h3,_⟩ := plant_remove ha h hm
      exact mem_filter.mpr ⟨h1,h2,h3⟩
    · intro w hw
      obtain ⟨h,hr,hx⟩ := mem_filter.mp hw
      exact (rose h hr hx).2.2
    · intro w hw
      obtain ⟨h,hm⟩ := mem_filter.mp hw
      exact (plant_remove ha h hm).2.2.2
    · intro w hw
      obtain ⟨h,hr,hx⟩ := mem_filter.mp hw
      exact rose_eval h hr hx f
  have reduce (p : Prop) [Decidable p] (z : ℤ) :
      (if p then (if p then z else 0) else 0) = (if p then z else 0) := by
    by_cases h : p <;> simp [h]
  simp only [h₁,h₂,sum_filter,sample,recover,reduce] at ht
  exact ht.symm

end PoweredCatalan
