import ConvexGrowth.Rotate
import ConvexGrowth.Width

/-! The exceptional erasure loop at an upper neighbor far beyond
the blocked cut. A singleton accepts v without an inequality. -/
namespace ConvexGrowth
open LocalConvex List

variable {e M J k v a b x y : ℕ} {p q : List ℕ}

def Progress (e M x y : ℕ) := x < y ∧ (e+M ≤ x → x+M ≤ y)

theorem erased_progress (hv : v < e) (ha : e ≤ a)
    (hh : 2*a+k < v+b) (M : ℕ) : Progress e M a b := by
  unfold Progress
  omega

theorem far_reduce (hv : v < e) (ha : e ≤ a) (hp : Good k (a::p)) (M J : ℕ) :
    ∃ (l : List ℕ) (z : ℕ) (s : List ℕ),
      a::p = l ++ z::s ∧ Good k (z::s) ∧ a ≤ z ∧
      (∀ x ∈ l, a ≤ x ∧ x < e+J) ∧
      (l++[z]).Pairwise (Progress e M) ∧
      (e+J ≤ z ∨ Accepts k v (z::s)) := by
  induction p generalizing a with
  | nil =>
    refine ⟨[],a,[],rfl,hp,le_refl _,by simp,by simp,.inr ?_⟩
    intro x y t hx
    simp at hx
  | cons b p ih =>
    by_cases h : e+J ≤ a ∨ v+b ≤ 2*a+k
    · refine ⟨[],a,b::p,rfl,hp,le_refl _,by simp,by simp,?_⟩
      rcases h with h|h
      · exact .inl h
      · refine .inr ?_
        intro x y t hx
        simp at hx
        omega
    have hh := erased_progress hv ha (k:=k) (b:=b) (by omega) M
    have hab := hh.1
    obtain ⟨l,z,s,he,hs,hz,hl,hpair,hend⟩ := ih (by omega : e ≤ b) hp.tail
    refine ⟨a::l,z,s,?_,hs,by omega,?_,?_,hend⟩
    · rw [cons_append,← he]
    · intro x hx
      rcases mem_cons.mp hx with hx|hx
      · omega
      · have := hl x hx
        omega
    rw [cons_append,pairwise_cons]
    refine ⟨?_,hpair⟩
    intro x hx
    have hb : b ≤ x := by
      rcases mem_append.mp hx with hx|hx
      · exact (hl x hx).1
      · exact (mem_singleton.mp hx).symm ▸ hz
    unfold Progress at hh ⊢
    omega

theorem few_short (h : p.Pairwise (Progress e M)) : strip e (e+M) p ≤ M := by
  have hn : p.Nodup := h.imp (fun hxy => hxy.1.ne)
  simpa using strip_le (t:=e) (b:=e+M) hn

theorem accepts_below (ha : b ≤ a+M) (hx : x < a-M) :
    Accepts k x (a::b::p) := by
  intro u d t h
  simp at h
  omega

theorem long_prefix (hk : k ≤ M) (hu : x < e-M) (hv : e < v)
    (h : Good k (e::p++x::v::q)) : p ≠ [] := by
  intro he
  subst p
  have hh : e+v ≤ 2*x+k := h [] _ _ _ _ rfl
  omega

end ConvexGrowth
