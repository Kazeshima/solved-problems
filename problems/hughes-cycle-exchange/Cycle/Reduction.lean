import Cycle.Separate

/-!
# A reduction to factors with the same alphabet and both ends equal

Any failure in the two-exterior-tag problem induces a failure on such a
pair of contiguous factors. The two exterior tags can change in the reduction.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

structure Matched (u v : List α) : Prop where
  alphabet : ∀ X, X ∈ u ↔ X ∈ v
  first : ∃ X a b, u = X::a ∧ v = X::b
  last : ∃ X a b, u.reverse = X::a ∧ v.reverse = X::b

def Obstruction (u v : List α) : Prop := ∃ l r, ¬ HasStep l r u v

def Hereditary (u v : List α) : Prop :=
  ∀ a b, a <:+: u → b <:+: v → Matched a b → Reversible a b

def SmallerOK (u v : List α) : Prop :=
  ∀ a b, a <:+: u → b <:+: v → a.length+b.length < u.length+v.length →
    ∀ l r, HasStep l r a b

theorem SmallerOK.parts (hh : SmallerOK (ins m) (base m)) {X : α}
    (he : m = s++(b,X)::t) (l r : Bool) :
    HasStep l b (ins s) (base s) ∧ HasStep b r (ins t) (base t) := by
  subst m
  have hp (c : Bool) : readSide c s <:+: readSide c (s++(b,X)::t) ∧
      readSide c t <:+: readSide c (s++(b,X)::t) := by
    rw [read_append]
    refine ⟨(List.prefix_append _ _).isInfix,?_⟩
    rw [read_cons]
    split
    · exact ⟨readSide c s ++ [X],[],by simp⟩
    exact (List.suffix_append _ _).isInfix
  have h₁ := hp true
  have h₂ := hp false
  constructor
  · apply hh _ _ h₁.1 h₂.1
    rw [←mask_size,←mask_size]
    simp
  apply hh _ _ h₁.2 h₂.2
  rw [←mask_size,←mask_size]
  simp
  omega

theorem SmallerOK.pivot (hh : SmallerOK (ins m) (base m)) {X : α}
    (hm : Best l r m) (hc : 5 ≤ jumps l r m)
    (hx : X ∈ readSide b m) (hne : X ∉ readSide (!b) m) :
    Occurs l r (ins m) (base m) (jumps l r m-2) := by
  obtain ⟨s,t,he⟩ := split_tag hx
  obtain ⟨hl,hr⟩ := hh.parts he l r
  subst m
  exact lower_private hm hne hc hl hr

theorem common_head {u v : List α} (hh : ¬ Separate u v) :
    ∃ X a b, u = X::a ∧ v = X::b := by
  apply Classical.byContradiction
  intro hn
  exact hh (fun X a b h₁ h₂ => hn ⟨X,a,b,h₁,h₂⟩)

theorem SmallerOK.shorten (hh : SmallerOK u v) (hn : ¬ Matched u v) (l r : Bool) :
    HasStep l r u v := by
  intro n ha hk
  by_cases hc : n ≤ 4
  · exact small_step ha hk hc
  obtain ⟨m,rfl,rfl,hm,rfl⟩ := ha
  have h5 : 5 ≤ jumps l r m := by omega
  by_cases hd : Separate (ins m) (base m)
  · exact lower_different hm hd h5 (fun _ _ b _ he => (hh.parts he l r).2)
  by_cases ht : Separate (ins m).reverse (base m).reverse
  · exact lower_last hm ht h5 (fun _ _ b _ he => (hh.parts he l r).1)
  apply Classical.byContradiction
  intro bad
  refine hn ⟨?_,common_head hd,common_head ht⟩
  intro X
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hy
    exact bad (hh.pivot (b:=true) hm h5 hx hy)
  intro hx
  apply Classical.byContradiction
  intro hy
  exact bad (hh.pivot (b:=false) hm h5 hx hy)

theorem Obstruction.reduce (hh : Obstruction u v) :
    ∃ a b, a <:+: u ∧ b <:+: v ∧ Matched a b ∧ ¬ Reversible a b ∧
      Obstruction a b ∧ SmallerOK a b := by
  let P := fun t : List α × List α => t.1 <:+: u ∧ t.2 <:+: v ∧ Obstruction t.1 t.2
  have ex : ∃ t, P t := ⟨(u,v),List.infix_refl _,List.infix_refl _,hh⟩
  obtain ⟨⟨a,b⟩,hp,hmin⟩ := smallest (fun t => t.1.length+t.2.length) ex
  simp only [P] at hp hmin
  obtain ⟨ha,hb,ho⟩ := hp
  have hs : SmallerOK a b := by
    intro c d h₁ h₂ hle l r
    apply Classical.byContradiction
    intro bad
    exact Nat.not_le.mpr hle (hmin (c,d) ⟨h₁.trans ha,h₂.trans hb,l,r,bad⟩)
  obtain ⟨l,r,hbad⟩ := ho
  have hm : Matched a b := Classical.byContradiction
    (fun hn => hbad (hs.shorten hn l r))
  exact ⟨a,b,ha,hb,hm,fun h => hbad (h.descend l r),⟨l,r,hbad⟩,hs⟩

theorem Hereditary.descend (hh : Hereditary u v) (l r : Bool) : HasStep l r u v := by
  apply Classical.byContradiction
  intro bad
  have ho : Obstruction u v := ⟨l,r,bad⟩
  obtain ⟨a,b,ha,hb,hm,hn,_⟩ := ho.reduce
  exact hn (hh a b ha hb hm)

theorem Hereditary.interval (hh : Hereditary u v) (ha : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k :=
  (hh.descend false false).interval ha

theorem counterexample_factor (ha : Attained u v n) (hk : 0 < k) (hkn : k ≤ n)
    (hn : ¬ Attained u v k) :
    ∃ a b, a <:+: u ∧ b <:+: v ∧ Matched a b ∧ ¬ Reversible a b ∧
      Obstruction a b ∧ SmallerOK a b :=
  Obstruction.reduce ⟨false,false,fun hs => hn (hs.interval ha k hk hkn)⟩

end Hughes.Cycle
