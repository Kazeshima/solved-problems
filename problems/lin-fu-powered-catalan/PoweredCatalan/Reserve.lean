import PoweredCatalan.Statistics

/-!
Leaving the rightmost unit untouched in a path starting with one unit
is equivalent to a free path from zero. The same three statistics are
obtained by adding a leaf as the final operation of the latter path.
-/

namespace PoweredCatalan
open Op Finset

def reserve : Op → Op
  | leaf => leaf
  | join i b r => join i b (r+1)

def pad (s : Trace) : Trace := s.map fun z => (z.1, reserve z.2)

variable {a : Word} {x M k : ℕ} {u v : Op} {s : Trace}

theorem reserve_inj : Function.Injective reserve := by
  intro o p h
  cases o <;> cases p <;> simp [reserve] at h ⊢
  exact h

theorem pad_inj : Function.Injective pad := by
  apply List.map_injective_iff.mpr
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  exact Prod.mk.injEq _ _ _ _ |>.mpr ⟨(Prod.mk.inj h).1,reserve_inj (Prod.mk.inj h).2⟩

@[simp] theorem labels_pad (s : Trace) : labels (pad s) = labels s := by
  simp [labels,pad,Function.comp_def]

@[simp] theorem reserve_fits : Fits (k+1) (reserve u) ↔ Fits k u := by
  cases u <;> simp [Fits,reserve]
  omega

theorem pad_width (s : Trace) : width 1 (pad s) = width 0 s + 1 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨i,o⟩
    cases o <;> simp [pad,width,reserve,act,← Nat.add_assoc]
    exact ih

theorem pad_walk (s : Trace) : Walk 1 (pad s) ↔ Walk 0 s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨i,o⟩
    change Walk 1 ((i,reserve o)::pad s) ↔ _
    rw [Walk,Walk,ih,pad_width,reserve_fits]

theorem pad_stats (s : Trace) :
    lastHit (pad s) = 0 ∧ adds (pad s) = adds s ∧ ticks (pad s) = ticks s := by
  induction s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p s ih =>
    rcases p with ⟨i,o⟩
    obtain ⟨a,b,c⟩ := ih
    rw [show pad ((i,o)::s) = (i,reserve o)::pad s from rfl]
    cases o <;> simp [lastHit,reserve,hit,a,adds,ticks,total,births,tick,
      show total births (pad s) = total births s from b,
      show total tick (pad s) = total tick s from c]

theorem unpad (ha : Alphabet M (labels s)) (h : lastHit s = 0) : ∃ t, s = pad t := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons z s ih =>
    rcases z with ⟨i,o⟩
    obtain ⟨⟨hi,_⟩,_,ht⟩ := ha.cons
    have ho : hit o ≠ 1 := by
      intro g
      rw [lastHit,if_pos g] at h
      omega
    rw [lastHit,if_neg ho] at h
    obtain ⟨t,rfl⟩ := ih ht h
    cases o with
    | leaf => exact ⟨(i,leaf)::t,rfl⟩
    | join a b r =>
      cases r with
      | zero => exact (ho rfl).elim
      | succ r => exact ⟨(i,join a b r)::t,rfl⟩

theorem nohit_paths (h : Alphabet M a) :
    ((paths 1 a).filter (fun w => lastHit w = 0)) = (paths 0 a).image pad := by
  ext w
  rw [mem_filter,mem_paths,mem_image]
  constructor
  · rintro ⟨⟨he,hv⟩,hz⟩
    obtain ⟨s,rfl⟩ := unpad (he.symm ▸ h) hz
    rw [labels_pad] at he
    exact ⟨s,mem_paths.mpr ⟨he,(pad_walk s).mp hv⟩,rfl⟩
  · rintro ⟨s,hv,rfl⟩
    obtain ⟨he,hw⟩ := mem_paths.mp hv
    exact ⟨⟨(labels_pad s).trans he,(pad_walk s).mpr hw⟩,(pad_stats s).1⟩

abbrev Test := ℕ → ℕ → ℕ → ℤ

def evolve (f : Test) (k l d : ℕ) : ℤ :=
  ∑ o ∈ choices k, f (act k o) (births o + l) (tick o + d)

theorem choices_zero : choices 0 = {leaf} := by
  ext o
  cases o <;> simp [Fits]

theorem bare (x : ℕ) (a : Word) (f : Test) :
    ∑ w ∈ paths 1 a, f (width 1 w) (adds w + 1) (ticks w) =
    ∑ w ∈ paths 0 (x::a), f (width 0 w) (adds w) (ticks w) := by
  induction a generalizing x f with
  | nil => simp [step_sum,paths,width,choices_zero,adds,ticks,total,act,births,tick]
  | cons y a ih =>
    rw [step_sum,step_sum (c:=0)]
    simpa only [evolve,width,adds,ticks,total,Nat.add_assoc] using ih y (evolve f)

end PoweredCatalan
