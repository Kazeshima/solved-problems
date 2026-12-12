import ConvexGrowth.Seam

/-! Prefix reversal and the creation and opening of cycles.
The original path and the circular part are lists of actual ranks. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List

variable {a b d k u v : ℕ} {l p q r : List ℕ}

/-- An end that retains its first neighbor accepts the new one. -/
def Accepts (k u : ℕ) (p : List ℕ) :=
  ∀ a d t, p = a::d::t → u+d ≤ 2*a+k

theorem accept_cons (ha : Good k p) (h : Accepts k u p) : Good k (u::p) := by
  match p with
  | [] | [_] => exact good_short (by simp)
  | a::d::t => exact good_cons.mpr ⟨h a d t rfl,ha⟩

theorem rotate (h : Good k (a::p++v::u::q)) (ha : Accepts k u (a::p++[v])) (hav : a ≤ v) :
    Good k ((a::p++[v]).reverse ++ u::q) := by
  obtain ⟨hl,hr⟩ := seam.mp h
  have hp := Good.front (q:=[u]) (p:=a::p++[v]) (by simpa using hl)
  have he := (accept_cons hp ha).rev
  simp only [reverse_cons,reverse_append,reverse_singleton,List.append_assoc,singleton_append,
    cons_append,reverse_nil,nil_append] at he ⊢
  exact (seam (p:=v::p.reverse)).mpr ⟨he,good_lower_first hr hav⟩

theorem rotate_inverse (a v u : ℕ) (p q : List ℕ) :
    ((a::p++[v]).reverse).reverse ++ u::q = a::p++v::u::q := by simp

theorem rotate_perm (a v u : ℕ) (p q : List ℕ) :
    ((a::p++[v]).reverse ++ u::q) ~ (a::p++v::u::q) := by
  simpa only [List.append_assoc,singleton_append] using
    ((reverse_perm (a::p++[v])).append (Perm.refl (u::q)))

theorem close_prefix (h : Good k (a::p++u::v::q)) (ha : Accepts k u (a::p++[u]))
    (hav : a ≤ v) : Cycle k a p u ∧ Good k (v::q) := by
  obtain ⟨hl,hr⟩ := seam.mp h
  have hlo : Good k (a::p++[u,a]) := by
    have := lower_last (p:=a::p++[u]) (b:=v) (by simpa using hl) hav
    simpa using this
  have hp : Good k (a::p++[u]) :=
    Good.front (q:=[v]) (by simpa using hl)
  have hu := accept_cons hp ha
  refine ⟨?_,hr.tail⟩
  unfold Cycle
  cases p with
  | nil => exact good_cons.mpr ⟨(good_cons.mp hu).1,hlo⟩
  | cons d p => exact good_cons.mpr ⟨(good_cons.mp hu).1,hlo⟩

theorem absorb_cycle (hc : Cycle k v p u) (hp : Good k (a::q))
    (ha : Accepts k u (a::q)) (hav : a ≤ v) : Good k (v::p++u::a::q) := by
  apply seam.mpr
  refine ⟨?_,accept_cons hp ha⟩
  have hh : Good k (v::p++[u,v]) := hc.tail
  have := lower_last (p:=v::p++[u]) (b:=v) (by simpa using hh) hav
  simpa using this

end ConvexGrowth
