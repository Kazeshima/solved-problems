import NoGap.Upper

/-!
# Counting the gaps enlarged by a unary prefix

Expansion x v w p d records the insertion of p copies of x into v.
Of the gaps immediately before non-x letters, exactly d grow. The
final x-gap is left uncharged, so it can merge with a terminal marker.
-/

namespace Hughes.Gap
variable {α : Type} {v w : List α} {x y z : α} {a b d p : Nat}

def occupied (i : Nat) : Nat := if i=0 then 0 else 1

inductive Expansion (x : α) : List α → List α → Nat → Nat → Prop
  | last (a p : Nat) : Expansion x (run x a) (run x (a+p)) p 0
  | gap {v w p d} (a b : Nat) (z : α) (hz : z ≠ x) (h : Expansion x v w p d) :
      Expansion x (run x a++z::v) (run x (a+b)++z::w) (b+p) (occupied b+d)

namespace Expansion

theorem prepend (h : Expansion x v w p d) : Expansion x (x::v) (x::w) p d := by
  cases h with
  | last a p => simpa [Nat.succ_add,run_succ] using last (x:=x) (a+1) p
  | gap a b z hz h => simpa [Nat.succ_add,run_succ] using h.gap (a+1) b z hz

theorem extra (h : Expansion x v w p d) : ∃ e, Expansion x v (x::w) (p+1) e := by
  cases h with
  | last a p =>
    exact ⟨0,by simpa [Nat.add_assoc,run_succ] using last (x:=x) a (p+1)⟩
  | @gap v w p d a b z hz h =>
    refine ⟨occupied (b+1)+d,?_⟩
    simpa [Nat.succ_add,run_succ] using h.gap a (b+1) z hz

theorem slots (h : Expansion x v w p d) (y : α) (r : List α) :
    Insert (d+1) (run x p++[y]) (v++r) (w++[y]++r) := by
  induction h with
  | last a p =>
    rw [run_add]
    simpa using one (run x a) r (run x p++[y])
  | @gap v w p d a b z hz h ih =>
    cases b with
    | zero =>
      simpa [occupied] using prepend_base ih (run x a++[z])
    | succ b =>
      have hh := Insert.step (run x a) (run x (b+1)) (prepend_base ih [z])
      rw [run_add x a,run_add x (b+1)]
      simpa [occupied,Nat.add_comm 1] using hh

end Expansion

theorem Expansion.extra_last (h : Expansion x v w p d) : Expansion x v (w++[x]) (p+1) d := by
  induction h with
  | last a p =>
    rw [← run_end,Nat.add_assoc]
    exact last a (p+1)
  | gap a b z hz h ih =>
    rw [List.append_assoc,List.cons_append,Nat.add_assoc b]
    exact ih.gap a b z hz

theorem Weave.expand (h : Weave (run x p) v w) : ∃ d, Expansion x v w p d := by
  generalize he : run x p = u at h
  induction h generalizing p with
  | empty =>
    have hh := congrArg List.length he
    simp at hh
    subst p
    exact ⟨0,Expansion.last 0 0⟩
  | left z _ ih =>
    cases p with
    | zero => simp at he
    | succ p =>
      rw [run_succ] at he
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      obtain ⟨_,hh⟩ := ih he'
      exact hh.extra
  | right z _ ih =>
    obtain ⟨d,hh⟩ := ih he
    by_cases hz : z = x
    · subst z
      exact ⟨d,hh.prepend⟩
    · exact ⟨d,by simpa [occupied] using hh.gap 0 0 z hz⟩

variable [DecidableEq α]

def other (x : α) : List α → Nat
  | [] => 0
  | z::w => (if z=x then 0 else 1) + other x w

@[simp] theorem other_run (x : α) (n : Nat) : other x (run x n) = 0 := by
  induction n <;> simp [run_succ,other, *]

@[simp] theorem other_append (x : α) (v w : List α) :
    other x (v++w) = other x v + other x w := by
  induction v <;> simp [other,Nat.add_assoc, *]

theorem Expansion.bounds (h : Expansion x v w p d) : d ≤ p ∧ d ≤ other x v := by
  induction h with
  | last => omega
  | gap a b z hz _ ih =>
    simp [other,hz,occupied]
    split <;> omega

theorem terminal_bound {n : Nat} (h : Exact n (run x p++[y]) v w) :
    n ≤ p+1 ∧ n ≤ other x v + 1 := by
  obtain ⟨l,r,s,t,rfl,rfl,hl,hr⟩ := (Weave.from_insert h.2.1).marker
    (a:=run x p) (x:=y) (b:=[]) (by simp)
  have he := hr.empty_left
  subst t
  obtain ⟨d,hd⟩ := hl.expand
  have hh := h.2.2 _ (Nat.succ_pos d) (hd.slots y r)
  have := hd.bounds
  rw [other_append]
  omega

theorem expand_any (x : α) (v : List α) (hp : d ≤ p) (hv : d ≤ other x v) :
    ∃ w, Expansion x v w p d := by
  induction v generalizing p d with
  | nil =>
    simp [other] at hv
    subst d
    exact ⟨_,Expansion.last 0 p⟩
  | cons z v ih =>
    by_cases hz : z=x
    · subst z
      simp [other] at hv
      obtain ⟨_,hh⟩ := ih hp hv
      exact ⟨_,hh.prepend⟩
    · simp [other,hz] at hv
      cases d with
      | zero =>
        obtain ⟨a,ha⟩ := ih hp (Nat.zero_le _)
        exact ⟨z::a,by simpa [occupied] using ha.gap 0 0 z hz⟩
      | succ d =>
        cases p with
        | zero => omega
        | succ p =>
          obtain ⟨a,ha⟩ := ih (p:=p) (d:=d) (by omega) (by omega)
          exact ⟨x::z::a,by simpa [occupied,Nat.add_comm 1] using ha.gap 0 1 z hz⟩

theorem expand_early (x : α) (v : List α) (hp : d < p) (hv : d ≤ other x v) :
    ∃ t, Expansion x v (t++[x]) p d := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨w,hh⟩ := expand_any x v (by omega : d ≤ p) hv
    exact ⟨w,hh.extra_last⟩

end Hughes.Gap
