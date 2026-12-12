import ConvexGrowth.WindowCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Any subgraph obtained by retaining some legal commands.
The construction is useful for finite lower-bound certificates. -/
namespace ConvexGrowth.Window

abbrev Edges := State → Finset (ℕ × ℕ)

def Subgraph (k W : ℕ) (E : Edges) :=
  ∀ s, ∀ c ∈ E s, Legal k W s c.1 c.2

def mulAdj (E : Edges) (x : State → ℕ) (s : State) :=
  ∑ c ∈ E s, x (advance s c.1 c.2)

def ways (E : Edges) : ℕ → State → Finset Commands
  | 0, s => if s = root then {[]} else ∅
  | n+1, s => (E s).biUnion fun c =>
      (ways E n (advance s c.1 c.2)).image (List.cons c)

variable {E : Edges} {k W n : ℕ} {s : State} {c : Commands}

theorem ways_spec (he : Subgraph k W E) (hc : c ∈ ways E n s) :
    Allowed k W s c ∧ lastState s c = root ∧ c.length=n := by
  induction n generalizing s c with
  | zero =>
    by_cases h : s=root
    · simp [ways,h] at hc
      subst c
      exact ⟨trivial,h,rfl⟩
    simp [ways,h] at hc
  | succ n ih =>
    rw [ways] at hc
    obtain ⟨⟨d,r⟩,hd,hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha,hl,hn⟩ := ih hq
    exact ⟨⟨he _ _ hd,ha⟩,hl,congrArg Nat.succ hn⟩

theorem ways_le (he : Subgraph k W E) (n : ℕ) :
    (ways E n root).card ≤ returnCount k W n := by
  let f : ↥(ways E n root) → Returns k W n := fun c =>
    let h := ways_spec he c.property
    ⟨_,⟨h.1,h.2.1⟩,h.2.2⟩
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun c : Returns k W n => c.val) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem ways_succ (E : Edges) (n : ℕ) (s : State) :
    (ways E (n+1) s).card = mulAdj E (fun t => (ways E n t).card) s := by
  rw [ways,Finset.card_biUnion,mulAdj]
  · apply Finset.sum_congr rfl
    intro c _
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro c ha hb
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q,_,h⟩ := Finset.mem_image.mp hb
  exact hab (List.cons.inj h).1.symm

end ConvexGrowth.Window
