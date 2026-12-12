import LocalConvex.Shape

/-! Concatenation and blocks sampled from sequences of integers. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q t : List ℕ} {a b c d e f g h k : ℕ}

theorem good_join (hp : Good k (p ++ [c,d])) (hq : Good k (e::f::q))
    (h₁ : c+e ≤ 2*d+k) (h₂ : d+f ≤ 2*e+k) :
    Good k (p ++ [c,d] ++ e::f::q) := by
  induction p with
  | nil => exact good_cons.mpr ⟨h₁,good_cons.mpr ⟨h₂,hq⟩⟩
  | cons x p ih =>
    have hh := ih hp.tail
    obtain ⟨u,v,r,he⟩ : ∃ u v r, p ++ [c,d] = u::v::r := by
      match p with
      | [] => exact ⟨_,_,_,rfl⟩
      | [_] => exact ⟨_,_,_,rfl⟩
      | _::_::_ => exact ⟨_,_,_,rfl⟩
    rw [cons_append,he] at hp
    rw [cons_append,he]
    rw [he] at hh
    exact good_cons.mpr ⟨(good_cons.mp hp).1,hh⟩

/-- A nontrivial word with its first two and last two entries exposed. -/
structure Segment (k : ℕ) (p : List ℕ) (a b c d : ℕ) : Prop where
  good : Good k p
  left : ∃ t, p = a :: b :: t
  right : ∃ t, p = t ++ [c,d]

theorem Segment.rev (h : Segment k p a b c d) : Segment k p.reverse d c b a := by
  refine ⟨h.good.rev,?_,?_⟩
  · obtain ⟨t,ht⟩ := h.right
    exact ⟨t.reverse,by simp [ht]⟩
  · obtain ⟨t,ht⟩ := h.left
    exact ⟨t.reverse,by simp [ht]⟩

theorem Segment.join (hp : Segment k p a b c d) (hq : Segment k q e f g h)
    (h₁ : c+e ≤ 2*d+k) (h₂ : d+f ≤ 2*e+k) : Segment k (p++q) a b g h := by
  constructor
  · obtain ⟨s,rfl⟩ := hp.right
    obtain ⟨t,rfl⟩ := hq.left
    exact good_join hp.good hq.good h₁ h₂
  · obtain ⟨s,rfl⟩ := hp.left
    exact ⟨s++q,rfl⟩
  · obtain ⟨s,rfl⟩ := hq.right
    exact ⟨p++s,by simp⟩

def sample (v : ℕ → ℕ) (first size : ℕ) :=
  (range size).map (fun j => v (first+j))

theorem sample_cons (v : ℕ → ℕ) (i n : ℕ) :
    sample v i (n+1) = v i :: sample v (i+1) n := by
  rw [sample,sample,range_succ_eq_map,map_cons,map_map,Nat.add_zero]
  congr 2
  funext j
  simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem sample_last (v : ℕ → ℕ) (i n : ℕ) :
    sample v i (n+1) = sample v i n ++ [v (i+n)] := by
  simp [sample,range_succ]

theorem mem_sample {v : ℕ → ℕ} {x i n : ℕ} :
    x ∈ sample v i n ↔ ∃ j, i ≤ j ∧ j < i+n ∧ v j = x := by
  simp only [sample,mem_map,mem_range]
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨i+j,by omega,by omega,hx⟩
  · rintro ⟨j,hj,hj',hx⟩
    exact ⟨j-i,by omega,by rwa [Nat.add_sub_of_le hj]⟩

theorem sample_good (v : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, v j+v (j+2) ≤ 2*v (j+1)+k) : Good k (sample v i n) := by
  induction n generalizing i with
  | zero => exact good_short (by simp [sample])
  | succ n ih =>
    rw [sample_cons]
    have ht := ih (i+1)
    match n with
    | 0 | 1 => exact good_short (by simp [sample])
    | n+2 =>
      rw [sample_cons,sample_cons] at ht ⊢
      exact good_cons.mpr ⟨h i,ht⟩

theorem sample_segment (v : ℕ → ℕ) (i n : ℕ) (hn : 2 ≤ n)
    (h : ∀ j, v j+v (j+2) ≤ 2*v (j+1)+k) :
    Segment k (sample v i n) (v i) (v (i+1)) (v (i+n-2)) (v (i+n-1)) := by
  refine ⟨sample_good _ _ _ h,?_,?_⟩
  · obtain ⟨n,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [sample_cons,sample_cons]
    exact ⟨_,rfl⟩
  · obtain ⟨n,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [sample_last,sample_last,append_assoc]
    exact ⟨sample v i n, by rw [show i+(n+2)-2=i+n by omega,
      show i+(n+2)-1=i+(n+1) by omega]; rfl⟩

end ConvexPatterns
