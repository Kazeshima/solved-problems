import ConvexLarge.Bins

/-! Record the order of occurrence in each quotient class. -/
namespace ConvexLarge
open List

variable {m n i : ℕ} {p q w : List ℕ}

def binsOf (m : ℕ) (h : p ~ range n) : Bins m n :=
  fun i => ⟨bucket m i.val p, mem_toFinset.mpr (mem_permutations.mpr (bucket_perm h _ _))⟩

def expand (b : Bins m n) (i : ℕ) : List ℕ :=
  if hi : i < n/m+1 then (b ⟨i,hi⟩).val else []

theorem expand_perm (b : Bins m n) (i : ℕ) : expand b i ~ bucket m i (range n) := by
  unfold expand
  split
  next hi => exact mem_permutations.mp (mem_toFinset.mp (b ⟨i,hi⟩).property)
  next hi => rw [bucket_empty (by omega : n/m < i)]

theorem expand_binsOf (m i : ℕ) (h : p ~ range n) :
    expand (binsOf m h) i=bucket m i p := by
  unfold expand
  split
  · rfl
  next hi =>
    have hh := bucket_perm h m i
    rw [bucket_empty (by omega : n/m < i)] at hh
    exact (perm_nil.mp hh).symm

theorem sort_injective (hp : p ~ range n) (hq : q ~ range n)
    (he : p.map (· /m)=q.map (· /m)) (hb : binsOf m hp=binsOf m hq) : p=q := by
  refine reconstruct he (fun i => ?_)
  rw [← expand_binsOf _ _ hp,← expand_binsOf _ _ hq,hb]

def Histogram (m n : ℕ) (w : List ℕ) :=
  ∀ i, (bucket m i (range n)).length=w.count i

theorem Histogram.lift (h : Histogram m n w) (b : Bins m n) :
    ∃ p : List ℕ, ∃ hp : p ~ range n, p.map (· /m)=w ∧ binsOf m hp=b := by
  have hn (i : ℕ) : (expand b i).length=w.count i :=
    (expand_perm b i).length_eq.trans (h i)
  have hh (i : ℕ) : ∀ x ∈ expand b i, x/m=i := by
    intro x hx
    exact (mem_bucket.mp ((expand_perm b i).mem_iff.mp hx)).2
  obtain ⟨p,hp,hb⟩ := construct m w (expand b) hn hh
  have he : p ~ range n := by
    apply perm_of_buckets (m:=m)
    intro i
    rw [hb]
    exact expand_perm b i
  refine ⟨p,he,hp,?_⟩
  funext i
  apply Subtype.ext
  change bucket m i.val p = _
  rw [hb,expand,dif_pos i.isLt]

end ConvexLarge
