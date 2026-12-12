import ConvexLarge.Euler
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Two permutations provide fixed auxiliary edges. An invariant-set
condition lets one of these be reserved as a last exit at each state. -/
namespace ConvexLarge
open List
variable {V : Type} [DecidableEq V] [Fintype V] {Q R : Queues V}
  {x : V} {d : V → ℕ} {a b : Equiv.Perm V}

def concatQ (Q R : Queues V) : Queues V := fun x => Q x ++ R x

theorem Balanced.append (hq : Balanced Q) (hr : Balanced R) : Balanced (concatQ Q R) := by
  intro v
  have he : incoming (concatQ Q R) v = incoming Q v + incoming R v := by
    simp [incoming,concatQ,Finset.sum_add_distrib]
  rw [he,hq,hr]
  simp [concatQ]

omit [DecidableEq V] [Fintype V] in
theorem Drains.append (h : Drains R x d) (Q : Queues V) : Drains (concatQ Q R) x d := by
  intro u hu
  obtain ⟨t,v,he,hv⟩ := h u hu
  exact ⟨Q u ++ t,v,by simp [concatQ,he],hv⟩

def Pairing (a b : Equiv.Perm V) (Q : Queues V) :=
  ∀ v, Q v=[a v,b v] ∨ Q v=[b v,a v]

omit [DecidableEq V] [Fintype V] in
theorem Pairing.two (h : Pairing a b Q) (v : V) : (Q v).length=2 := by
  rcases h v with ht|ht <;> simp [ht]

omit [DecidableEq V] [Fintype V] in
theorem Pairing.one_of (h : Pairing a b Q) {v w : V} (he : w ∈ Q v) :
    w=a v ∨ w=b v := by
  rcases h v with ht|ht
  · simpa [ht] using he
  simpa [ht,or_comm] using he

theorem Pairing.balanced (h : Pairing a b Q) : Balanced Q := by
  intro u
  let f (z : V) : ℕ := if z=u then 1 else 0
  have he (v : V) : (Q v).count u = f (a v) + f (b v) := by
    rcases h v with ht|ht <;> simp [ht,count_cons,f,Nat.add_comm]
  unfold incoming
  simp_rw [he]
  rw [Finset.sum_add_distrib,Equiv.sum_comp a,Equiv.sum_comp b,h.two]
  simp [f]

omit [DecidableEq V]

inductive Steps (a b : Equiv.Perm V) (x : V) : ℕ → V → Prop
  | start : Steps a b x 0 x
  | first {n v} : Steps a b x n (a v) → Steps a b x (n+1) v
  | second {n v} : Steps a b x n (b v) → Steps a b x (n+1) v

def Connected (a b : Equiv.Perm V) (x : V) :=
  ∀ P : V → Prop, P x → (∀ v, P (a v) ↔ P v) → (∀ v, P (b v) ↔ P v) → ∀ v, P v

theorem invariant (a : Equiv.Perm V) (P : V → Prop) (h : ∀ v, P (a v) → P v)
    (v : V) : P (a v) ↔ P v := by
  let g : Subtype P → Subtype P := fun u => ⟨a.symm u.val,h _ (by simp [u.property])⟩
  have hi : Function.Injective g := fun _ _ he =>
    Subtype.ext (a.symm.injective (congrArg Subtype.val he))
  refine ⟨h v,fun hv => ?_⟩
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp hi ⟨v,hv⟩
  have he : a.symm u.val=v := congrArg Subtype.val hu
  rw [← he,a.apply_symm_apply]
  exact u.property

theorem Connected.depth (hc : Connected a b x) :
    ∃ d : V → ℕ, ∀ v, v ≠ x → d (a v) < d v ∨ d (b v) < d v := by
  classical
  have hh : ∀ v, ∃ n, Steps a b x n v := by
    let P (v : V) := ∃ n, Steps a b x n v
    refine hc P ⟨0,.start⟩ (invariant a P ?_) (invariant b P ?_)
    · rintro v ⟨n,h⟩; exact ⟨n+1,.first h⟩
    · rintro v ⟨n,h⟩; exact ⟨n+1,.second h⟩
  refine ⟨fun v => Nat.find (hh v),?_⟩
  intro v hv
  change Nat.find (hh (a v)) < Nat.find (hh v) ∨ Nat.find (hh (b v)) < Nat.find (hh v)
  have he := Nat.find_spec (hh v)
  generalize Nat.find (hh v) = i at he ⊢
  cases he with
  | start => contradiction
  | first h => exact .inl (Nat.lt_succ_of_le (Nat.find_min' (hh _) h))
  | second h => exact .inr (Nat.lt_succ_of_le (Nat.find_min' (hh _) h))

theorem Connected.guide (hc : Connected a b x) :
    ∃ (R : Queues V) (d : V → ℕ), Pairing a b R ∧ Drains R x d := by
  obtain ⟨d,hd⟩ := hc.depth
  let R (v : V) := if d (a v) < d v then [b v,a v] else [a v,b v]
  refine ⟨R,d,?_,?_⟩
  · intro v
    unfold R
    split <;> simp
  intro v hv
  by_cases hh : d (a v) < d v
  · exact ⟨[b v],a v,by simp [R,hh],hh⟩
  exact ⟨[a v],b v,by simp [R,hh],(hd v hv).resolve_left hh⟩

end ConvexLarge
