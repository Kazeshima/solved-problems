import Shared.Changed
import Shared.Retag

/-!
Any representation after the exchange either admits an immediate
transfer or preserves the first tag after the aligned cut. In the
latter case an improvement can only come from the right.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {d e f z : List α}

def rest (e f : List α) (r : Mask α) := ink false (e++f)++ink true e++r

theorem lock (hd : d ≠ []) (he : e ≠ []) (hu : ins l = z++d)
    (hn : (d++e).Nodup) (hc : Neat ((l++ink false d)++rest e f r))
    (h : Same ((l++ink false d)++rest e f r) m) :
    ∃ p q, m = p++q ∧ Same (l++ink false d) p ∧ Same (rest e f r) q := by
  obtain ⟨a,x,rfl⟩ := last_split d (List.length_pos_iff.mpr hd)
  cases e with
  | nil => contradiction
  | cons y e =>
    have ne : x ≠ y := by
      intro hx
      subst y
      exact Once.nodup hn x a [] e (by simp)
    refine pin h hc ne ⟨showWord l++a,by simp⟩ (w:=e++f++(y::e) ++ showWord r)
      (by simp [rest]) ⟨z++a,?_⟩ ⟨base l++a,by simp [base]⟩
    simp [ins] at hu ⊢
    exact hu

theorem separate (hd : d ≠ []) (he : e ≠ []) (hu : ins l = z++d)
    (hn : (d++e).Nodup) (hc : Neat (l++low d e f false false++r))
    (h : Same (l++low d e f false false++r) m) :
    ∃ p s q, m = p++ink s d++q ∧ showWord p = showWord l ∧
      Same (l++ink false d) (p++ink s d) ∧ Same (rest e f r) q ∧
      ((∃ t b, q = ink t (e++f)++ink (!t) e++b ∧ showWord b = showWord r) ∨
       (f ≠ [] ∧ Shared.hd q false = false)) := by
  have hc' : Neat ((l++ink false d)++rest e f r) := by simpa [rest,low] using hc
  have hs : Same ((l++ink false d)++rest e f r) m := by simpa [rest,low] using h
  obtain ⟨p,q,rfl,hp,hq⟩ := lock hd he hu hn hc' hs
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mask (show showWord p = showWord l ++ d by simpa using hp.word.symm)
  have hi : ins (a++b) = z++d := hp.left.symm.trans (by simpa [ins] using hu)
  have hj : base (a++b) = base l++d := hp.right.symm.trans (by simp [base])
  obtain ⟨s,rfl⟩ := solid_end hb hd (nd_left hn) hi hj
  refine ⟨a,s,q,rfl,ha,hp,hq,?_⟩
  have h₁ : ins (l++low d e f false false++r) = z++(d++e)++ins r := by
    simp [ins] at hu
    simp [ins,low,hu]
  have h₂ : base (l++low d e f false false++r) = base l++(d++e)++(f++base r) := by
    simp [base,low]
  have hm := Mixed.of_long hn (by
    simp; have := List.length_pos_iff.mpr hd; have := List.length_pos_iff.mpr he; omega)
  obtain ⟨_,h₃,h₄,_⟩ := hc h₁ h₂ hm
  by_cases hf : f = []
  · subst f
    left
    simpa [rest] using adjacent_double (r:=r) (m:=q)
      (by simpa [rest] using hq) he (nd_right hn) h₃.drop h₄.drop
  by_cases hh : Shared.hd q false = true
  · obtain ⟨t,ht,ht'⟩ := forced_front hq hc'.post he hf (nd_right hn) h₄.drop hh
    exact Or.inl ⟨true,t,ht,ht'⟩
  · exact Or.inr ⟨hf,by simpa using hh⟩

theorem transfer (i j : Bool) (hd : d ≠ []) (he : e ≠ [])
    {p q : Mask α} {s t : Bool}
    (h : Same (l++low d e f false false++r) (p++low d e f s t++q))
    (ha : showWord p = showWord l) (hb : showWord q = showWord r) :
    ∃ n, Same (l++high d e f false false++r) n ∧
      walk i n j ≤ walk i (p++low d e f s t++q) j + 2 := by
  refine ⟨_,?_,retag hd he f s t p q i j⟩
  rcases h with ⟨h₀,h₁,h₂⟩
  constructor
  · simp [ha,hb]
  · simpa only [ins,read_append,high_read] using h₁
  · simpa only [base,read_append,high_read] using h₂

end Hughes.Gap.Shared
