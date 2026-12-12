import Transition.Room
import NoGap.Aligned

/-!
# Forcing the first y of the two-run source

The first y of the output must already come from the two-run
source in our exterior witnesses. The native source either has
a different first non-x letter, begins with too many copies of x,
or disagrees at the double y in a prescribed prefix.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

def Locked (x y : α) (p i : Nat) (V W : List α) :=
  ∀ L R S T : List α, V=L++R → W=S++y::T → Weave (run x p) L S →
    L=run x i ∧ S=run x (p+i)

private theorem next_step (h : Weave (run x (a+1)) L S) (hs : S++T=y::W) :
    (y=x ∧ ∃ D, D++T=W ∧ Weave (run x a) L D) ∨
    (∃ B D, L=y::B ∧ D++T=W ∧ Weave (run x (a+1)) B D) := by
  rw [run_succ] at h
  cases h with
  | left t h =>
    obtain ⟨he,hd⟩ := List.cons.inj hs
    exact Or.inl ⟨he.symm,_,hd,h⟩
  | right t h =>
    obtain ⟨rfl,hd⟩ := List.cons.inj hs
    rw [run_succ]
    exact Or.inr ⟨_,_,rfl,hd,h⟩

theorem clash (hx : x≠y) (hz : z≠y) (ha : b<a)
    (h : Weave (run x a) L S) (hv : L++R=run y (b+1)++z::V)
    (hs : S++T=zig x y b++y::y::W) : False := by
  induction b generalizing a L S with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      rcases next_step h (show S++T=y::y::W from hs) with ⟨he,_⟩|⟨B,D,rfl,hd,hb⟩
      · exact hx he.symm
      have hh := (List.cons.inj hv).2
      rcases next_step hb hd with ⟨he,_⟩|⟨C,E,rfl,_,_⟩
      · exact hx he.symm
      exact hz (List.cons.inj hh).1.symm
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [zig,List.cons_append] at hs
      rcases next_step h hs with ⟨he,_⟩|⟨B,D,rfl,hd,hb⟩
      · exact hx he.symm
      rw [run_succ,List.cons_append,List.cons_append] at hv
      have hh := (List.cons.inj hv).2
      rw [List.cons_append] at hd
      rcases next_step hb hd with ⟨_,E,he,hB⟩|⟨C,E,rfl,_,_⟩
      · exact ih (by omega) hB hh he
      rw [run_succ,List.cons_append,List.cons_append] at hh
      exact hx (List.cons.inj hh).1

private theorem fixed_head (hx : x≠y) (i p : Nat) (W : List α)
    (hv : L=run x L.length) (h : Weave (run x p) L S)
    (hs : run x (p+i)++y::W=S++y::T) : L=run x i ∧ S=run x (p+i) := by
  have he : S=run x (p+L.length) := by
    have hg : Weave (run x p) (run x L.length) S := by rw [←hv]; exact h
    exact hg.same
  rw [he] at hs
  have hh := (run_compare hx.symm hx.symm hs).1
  have hi : L.length=i := by omega
  rw [he,hi,←hi]
  exact ⟨hv,rfl⟩

theorem locked (hx : x≠y) (hz : z≠x)
    (h : z≠y ∨ p<a ∨
      ∃ b t v F, b<a ∧ t≠y ∧ z::V=run y (b+1)++t::v ∧
        y::W=zig x y b++y::y::F) :
    Locked x y p i (run x (a+i)++z::V) (run x (p+i)++y::W) := by
  intro L R S T hv hs hw
  obtain ⟨d,hd⟩ := hw.expand
  cases hd with
  | last l p =>
    exact fixed_head hx i p W (by simp) hw hs
  | @gap A B c d l g r hr he =>
    rw [List.append_assoc,List.cons_append] at hv hs
    obtain ⟨rfl,rfl,hv'⟩ := run_compare hr hz hv.symm
    obtain ⟨hi,hr',hs'⟩ := run_compare hr hx.symm hs.symm
    subst r
    rcases h with hn|hn|⟨b,t,v,F,hb,ht,h₁,h₂⟩
    · exact False.elim (hn rfl)
    · omega
    have hh : c=a := by omega
    subst c
    apply False.elim
    exact clash (R:=R) (V:=v) (T:=y::T) (W:=F) hx ht hb ((he.weave).right y)
      (by rw [List.cons_append,hv',h₁]) (by rw [List.cons_append,hs',h₂])

end Hughes.Gap.Transition
