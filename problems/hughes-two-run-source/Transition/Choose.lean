import Transition.Tight

/-!
# Choosing enlarged gaps

When counting runs of the native word, the untouched first gap
protects an additional start. A request for just one native run
uses all new letters before the word.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable [DecidableEq α]

theorem first_gap (x : α) (V : List α) (h : 0 < other x V) :
    ∃ a z L, z ≠ x ∧ V = run x a++z::L := by
  induction V with
  | nil => simp [other] at h
  | cons z V ih =>
    by_cases hz : z=x
    · subst z
      simp [other] at h
      obtain ⟨a,t,L,ht,rfl⟩ := ih h
      exact ⟨a+1,t,L,ht,by simp [run_succ]⟩
    · exact ⟨0,z,V,hz,rfl⟩

theorem Tight.make (x : α) (V : List α) (hd : 0 < d) (hp : d ≤ p) (hv : d ≤ other x V) :
    ∃ S, Tight x V S p d := by
  induction d generalizing p V with
  | zero => omega
  | succ d ih =>
    obtain ⟨a,z,L,hz,rfl⟩ := first_gap x V (by omega)
    simp [other,hz] at hv
    cases d with
    | zero =>
      have hn : p≠0 := by omega
      exact ⟨_,by simpa [occupied,hn] using (Tight.plain x L).gap a p z hz⟩
    | succ d =>
      obtain ⟨S,hS⟩ := ih L (by omega) (by omega : d+1 ≤ p-1) (by omega)
      exact ⟨_,by simpa [occupied,show 1+(p-1)=p by omega,Nat.add_comm 1 (d+1)] using hS.gap a 1 z hz⟩

def LastBlock (d : Nat) (V A W : List α) :=
  ∃ L S R, V=L++R ∧ W=S++R ∧ Insert d L A S

omit [DecidableEq α] in
theorem Tight.attach (h : Tight x V W p d) (A : List α) :
    LastBlock d (A++V) (run x p) (A++W) := by
  induction h generalizing A with
  | last a =>
    exact ⟨[],[],_,rfl,rfl,Insert.zero []⟩
  | @gap v w p d a b z hz h ih =>
    cases b with
    | zero =>
      simpa [occupied] using ih (A++run x a++[z])
    | succ b =>
      obtain ⟨L,S,R,hL,hS,he⟩ := ih (run x a++[z])
      refine ⟨A++L,A++(run x (b+1)++S),R,?_,?_,?_⟩
      · simpa using congrArg (A++·) hL
      · rw [run_add x a,run_swap x a]
        simpa using congrArg (fun t => A++(run x (b+1)++t)) hS
      · rw [run_add x (b+1)]
        have hh : Insert d L (run x (b+1)++run x p) (run x (b+1)++S) := by
          induction b with
          | zero => exact cons_base he x
          | succ b ih =>
            rw [run_succ x (b+1)]
            exact cons_base ih x
        simpa [occupied,Nat.add_comm 1] using Insert.step [] A hh

structure Guarded (x : α) (V S : List α) (p d : Nat) : Prop where
  tight : ∃ e, Tight x V S p e
  endBlock : LastBlock d V (run x p) S
  pay : ∀ m : Mask α, ins m = V → base m = run x p → showWord m = S →
    d+1 ≤ starts false m

theorem guarded (x : α) (V : List α) (hp : 0 < p) (hd : d ≤ p) (hv : d < other x V) :
    ∃ S, Guarded x V S p d := by
  obtain ⟨a,z,L,hz,rfl⟩ := first_gap x V (by omega)
  simp [other,hz] at hv
  cases d with
  | zero =>
    refine ⟨run x p++(run x a++z::L),?_,⟨[],run x p,_,rfl,rfl,Insert.zero _⟩,?_⟩
    · refine ⟨1,?_⟩
      rw [←List.append_assoc,run_swap,←run_add]
      simpa [occupied,show p≠0 by omega] using (Tight.plain x L).gap a p z hz
    · intro m hm _ _
      exact starts_positive (by simp [hm])
  | succ d =>
    obtain ⟨S,hS⟩ := Tight.make x L (Nat.succ_pos d) hd (by omega)
    refine ⟨run x a++z::S,?_,?_,?_⟩
    · exact ⟨d+1,by simpa [occupied] using hS.gap a 0 z hz⟩
    · simpa using hS.attach (run x a++[z])
    · intro m hm hb hw
      have hh : FreeFirst x (ins m) (showWord m) p (d+1) :=
        ⟨a,z,L,S,hz,hm,hw,hS.expansion⟩
      exact hh.cost hb

end Hughes.Gap.Transition
