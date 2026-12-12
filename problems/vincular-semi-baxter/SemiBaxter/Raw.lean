import SemiBaxter.Sources
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-!
The four ordinary vincular predicates. The two letters written without
a dash are exactly the adjacent cons cells. A two-element sublist of
the prefix or suffix specifies two increasing *positions*.
-/

noncomputable section
namespace SemiBaxter
open Classical Family Side

inductive Pattern where
  | p2143
  | p2413
  | p1423
  | p3214
  deriving DecidableEq

open Pattern

def occurs (p : Pattern) (w : Word) : Prop :=
  match p with
  | p2143 => ∃ l r u v a b, w = l ++ u :: v :: r ∧
      a ∈ l ∧ b ∈ r ∧ u < a ∧ a < b ∧ b < v
  | p2413 => ∃ l r u v a b, w = l ++ v :: u :: r ∧
      a ∈ l ∧ b ∈ r ∧ u < a ∧ a < b ∧ b < v
  | p1423 => ∃ l r u v a b, w = l ++ u :: v :: r ∧
      [a,b].Sublist r ∧ u < a ∧ a < b ∧ b < v
  | p3214 => ∃ l r u v a b, w = l ++ u :: v :: r ∧
      [b,a].Sublist l ∧ u < a ∧ a < b ∧ b < v

def avoiders (p : Pattern) (n : ℕ) : Finset Word :=
  ((List.range' 1 n).permutations.toFinset).filter (fun w => ¬ occurs p w)

def family : Pattern → Family
  | p2143 | p2413 => A
  | p1423 | p3214 => B

def side : Pattern → Side
  | p2143 | p3214 => after
  | p2413 | p1423 => before

def orient : Pattern → Word → Word
  | p3214, w => w.reverse
  | _, w => w

@[simp] theorem orient_twice (p : Pattern) (w : Word) : orient p (orient p w) = w := by
  cases p <;> simp [orient]

theorem orient_inj (p : Pattern) : Function.Injective (orient p) :=
  Function.LeftInverse.injective (g := orient p) (orient_twice p)

theorem orient_perm (p : Pattern) (w : Word) : (orient p w).Perm w := by
  cases p
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · exact List.reverse_perm _

theorem rev_pair (l r : Word) (x y : ℕ) :
    (l ++ x :: y :: r).reverse = r.reverse ++ y :: x :: l.reverse := by simp

theorem avoid_iff (p : Pattern) (w : Word) :
    ¬ occurs p w ↔ Avoid (family p) (side p) (orient p w) := by
  cases p with
  | p2143 =>
    constructor
    · rintro hn l u v r he ⟨a,ha,b,hb,h⟩
      exact hn ⟨l,r,u,v,a,b,he,ha,hb,h⟩
    · rintro hn ⟨l,r,u,v,a,b,he,ha,hb,h⟩
      exact hn l u v r he ⟨a,ha,b,hb,h⟩
  | p2413 =>
    constructor
    · rintro hn l v u r he ⟨a,ha,b,hb,h⟩
      exact hn ⟨l,r,u,v,a,b,he,ha,hb,h⟩
    · rintro hn ⟨l,r,u,v,a,b,he,ha,hb,h⟩
      exact hn l v u r he ⟨a,ha,b,hb,h⟩
  | p1423 =>
    constructor
    · rintro hn l u v r he ⟨a,b,hab,h⟩
      exact hn ⟨l,r,u,v,a,b,he,hab,h⟩
    · rintro hn ⟨l,r,u,v,a,b,he,hab,h⟩
      exact hn l u v r he ⟨a,b,hab,h⟩
  | p3214 =>
    constructor
    · rintro hn l v u r he ⟨a,b,hab,h⟩
      have hw : w = r.reverse ++ u :: v :: l.reverse := by
        change w.reverse = _ at he
        rw [← rev_pair, ← he, List.reverse_reverse]
      exact hn ⟨r.reverse,l.reverse,u,v,a,b,hw,by simpa using hab.reverse,h⟩
    · rintro hn ⟨l,r,u,v,a,b,rfl,hab,h⟩
      exact hn r.reverse v u l.reverse (rev_pair _ _ _ _) ⟨a,b,by simpa using hab.reverse,h⟩

@[simp] theorem mem_avoiders {p : Pattern} {n : ℕ} {w : Word} :
    w ∈ avoiders p n ↔ w.Perm (List.range' 1 n) ∧ ¬ occurs p w := by
  simp [avoiders, List.mem_permutations]

theorem avoiders_eq (p : Pattern) (n : ℕ) :
    avoiders p n =
      ((catalogue (family p) (side p) n).map (orient p)).toFinset := by
  ext w
  rw [mem_avoiders, List.mem_toFinset, List.mem_map, avoid_iff]
  constructor
  · rintro ⟨hw,h⟩
    exact ⟨orient p w, catalogue_mem.mpr ⟨(orient_perm _ _).trans hw,h⟩,orient_twice _ _⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hp,ha⟩ := catalogue_mem.mp hv
    rw [orient_twice]
    exact ⟨(orient_perm _ _).trans hp,ha⟩

end SemiBaxter
