import Transition.Interior
import Marker.Exterior

/-!
# Where an output of high degree must lie

A cut from a mask gives two unary shuffles. Interior cuts constrain
the two charges. At an exterior cut all copies of the first letter
can instead be put at the beginning of the output.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool}

def Cost (side : Bool) (x y : α) (p q : Nat) (V W : List α) (n : Nat) :=
  if side then Exact n V (run x p++run y q) W else Exact n (run x p++run y q) V W

theorem Cost.flip (h : Cost side x y p q V W n) :
    Cost side y x q p V.reverse W.reverse n := by
  cases side <;> simp [Cost] at h ⊢ <;> simpa using reverse_exact h

theorem Cost.weave (h : Cost side x y p q V W n) :
    Weave (run x p++run y q) V W := by
  cases side <;> simp [Cost] at h
  · exact Weave.from_insert h.2.1
  · exact (Weave.from_insert h.2.1).swap

theorem cost_of_degree (h : Degree side x y p q V n) : ∃ W, Cost side x y p q V W n := by
  cases side <;> simpa [Cost,Degree,Attained] using h

theorem transition_slots (h : Expansion x L S p d) (h' : Expansion y R T q e) :
    Insert (d+e+1) (run x p++run y q) (L++R.reverse) (S++T.reverse) := by
  induction h with
  | last b p =>
    have hh := reverse_insert (h'.bundle (run x p))
    have ht := prepend_base hh (run x b)
    rw [run_add]
    simpa using ht
  | @gap v w p d i j z hz h ih =>
    cases j with
    | zero => simpa [occupied] using prepend_base ih (run x i++[z])
    | succ j =>
      have hh := Insert.step (run x i) (run x (j+1)) (prepend_base ih [z])
      rw [run_add x i,run_add x (j+1)]
      rw [show occupied (j+1)+d+e+1 = d+e+1+1 by simp [occupied]; omega]
      simpa using hh

theorem exact_cap (h : Exact n V A W) (he : Insert i V A W) : n ≤ max 1 i := by
  cases i with
  | zero =>
    have hh : ∀ {u v w : List α}, Insert 0 u v w → Insert 1 u v w := by
      intro u v w ht
      cases ht
      simpa using one [] v []
    exact h.2.2 1 (by decide) (hh he)
  | succ i =>
    have := h.2.2 _ (Nat.succ_pos _) he
    omega

theorem by_letters (h : Weave V A S) : Insert V.length V A S := by
  induction h with
  | empty => exact Insert.zero []
  | left z _ ih => exact Insert.step [] [z] ih
  | right z _ ih => exact cons_base ih z

variable [DecidableEq α]

def EdgeRoom (side : Bool) (y : α) (q : Nat) (V : List α) (k : Nat) : Prop :=
  k+1 ≤ q+fee side ∧ k+fee side ≤ other y V

def Room (side : Bool) (x y : α) (p q : Nat) (V : List α) (k : Nat) : Prop :=
  Interior side x y p q V k ∨ EdgeRoom side y q V k ∨ EdgeRoom side x p V.reverse k

theorem Room.flip (h : Room side x y p q V k) : Room side y x q p V.reverse k := by
  rcases h with ⟨L,R,rfl,hL,hR,ht⟩|he|he
  · exact Or.inl ⟨R.reverse,L.reverse,by simp,by simpa [other_reverse],by simpa [other_reverse],
      by simp only [other_reverse]; omega⟩
  · exact Or.inr (Or.inr (by simpa using he))
  · exact Or.inr (Or.inl he)

theorem inside (h : Cost side x y p q (L++R) (S++T) n)
    (hl : Weave (run x p) L S) (hr : Weave (run y q) R T)
    (hL : 0 < other x L) (hR : 0 < other y R) (hk : k < n) :
    Interior side x y p q (L++R) k := by
  refine ⟨L,R,rfl,hL,hR,?_⟩
  obtain ⟨d,hd⟩ := hl.expand
  have hh := hd.bounds
  cases side with
  | false =>
    obtain ⟨e,he⟩ := (show Weave (run y q) R.reverse T.reverse by simpa using hr.reverse).expand
    have hg := he.bounds
    rw [other_reverse] at hg
    have hi := transition_slots hd he
    simp [Cost,fee] at h hi ⊢
    have := h.2.2 _ (Nat.succ_pos _) hi
    omega
  | true =>
    obtain ⟨e,he⟩ := hr.expand
    obtain ⟨i,hi,hi',ha⟩ := hd.dual_slots
    obtain ⟨j,hj,hj',hb⟩ := he.dual_slots
    have hg := he.bounds
    simp [Cost,fee] at h ⊢
    have := exact_cap h (insert_concat ha hb)
    omega

theorem first_merged (h : Exact n (run x p++run y (q+1)) V (run x p++S))
    (hS : Weave (run y (q+1)) V S) (hk : k < n) (hk' : 2 ≤ k) (hp : 0 < p) :
    Room false x y p (q+1) V k := by
  have ht : k ≤ other y V := by
    obtain ⟨e,he⟩ := (show Weave (run y (q+1)) V.reverse S.reverse by simpa using hS.reverse).expand
    have hh := transition_slots (Expansion.last (x:=x) 0 p) he
    have hi := he.bounds
    rw [other_reverse] at hi
    have := h.2.2 (0+e+1) (Nat.succ_pos _) (by simpa using hh)
    omega
  obtain ⟨A,B,C,D,rfl,rfl,hA,hB⟩ := hS.marker (a:=[]) (x:=y) (b:=run y q)
    (by simp [run_succ])
  rw [other_append] at ht
  have he := hA.empty_left
  subst C
  have hb : Weave (run y (q+1)) B (y::D) := by rw [run_succ]; exact hB.left y
  obtain ⟨d,hd⟩ := hb.expand
  have hi := hd.bounds
  have hh : Insert (d+1) (run y (q+1)) B (y::D) := by simpa using hd.bundle []
  have hg := insert_concat (one [] A (run x p)) hh
  have hu : n ≤ 1+(d+1) := h.2.2 _ (by omega) (by simpa using hg)
  by_cases ha : other x A=0
  · have hh' : Insert q (run y q) B D := by simpa using by_letters hB
    have hv := insert_concat (one A [] (run x p++[y])) hh'
    have h₀ : A++run x p=run x p++A := by rw [zero_other ha,run_swap]
    have hn : n ≤ 1+q := by
      apply h.2.2 _ (by omega)
      rw [run_succ y q]
      simp only [List.append_nil,←List.append_assoc,h₀] at hv
      simpa using hv
    right; left
    simp [EdgeRoom,fee]
    omega
  · by_cases hq : k+1 ≤ q+1
    · right; left
      simp [EdgeRoom,fee]
      omega
    · left
      exact ⟨A,B,rfl,by omega,by omega,by simp [fee]; omega⟩

end Hughes.Gap.Transition
