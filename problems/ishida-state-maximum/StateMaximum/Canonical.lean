import StateMaximum.Protection

/-!
Explicit profiles for the finite lower bounds. Groups are [0,a) and
[a,n). They rank (0,1) and (1,0) respectively, followed by 2,3,...
At receivers 0 and 1 a second offer beats every first offer. Larger
sender labels break all remaining ties and win at the later receivers.
-/

open Finset
open StableMatching
namespace StateMaximum

variable {n : ℕ}

def pairAsk (a : ℕ) (e : Event n) : ℕ :=
  if a ≤ e.1.val ∧ e.2.val < 2 then 1 - e.2.val else e.2.val

def pairKeep (a : ℕ) (e : Event n) : ℕ :=
  if (e.2.val = 0 ∧ a ≤ e.1.val) ∨ (e.2.val = 1 ∧ e.1.val < a)
    then n + e.1.val else e.1.val

def pair (n a : ℕ) : Market n where
  ask := pairAsk a
  keep := pairKeep a
  ask_inj := by
    intro e f hp he
    apply Prod.ext hp
    apply Fin.ext
    unfold pairAsk at he
    rw [hp] at he
    split_ifs at he <;> omega
  keep_inj := by
    intro e f hr he
    refine Prod.ext (Fin.ext ?_) hr
    unfold pairKeep at he
    split_ifs at he <;> omega

/-- Each row uses one base-eight digit. Read positions from the right,
starting with sender 0. -/
def digit (word : ℕ) (p : Agent n) := word / (8 ^ p.val) % 8

def mask (H : Finset (Agent n)) := ∑ p ∈ H, 2^p.val

def assignment (word : ℕ) (p : Agent n) : Agent n :=
  ⟨digit word p % n,Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩

abbrev Table := ℕ → ℕ × ℕ

def estimate (t : Table) (H : Finset (Agent n)) : ℕ :=
  ∏ p ∈ univ \ H, (digit (t (mask H)).2 p + 1)

def check (I : Market n) (t : Table) (H : Finset (Agent n)) : Prop :=
  let μ : Agent n → Agent n := assignment (t (mask H)).1
  let c : Agent n → ℕ := digit (t (mask H)).2
  ∀ p r : Agent n, (if p ∈ H then I.ask (p,r) ≤ I.ask (p,μ p)
    else I.ask (p,r) < c p) →
    (∃ q ∈ H, μ q = r) ∧ (∀ q ∈ H, μ q = r → I.keep (p,r) ≤ I.keep (q,r))

instance (I : Market n) (t : Table) (H : Finset (Agent n)) : Decidable (check I t H) := by
  unfold check
  infer_instance

theorem certificate_bound (I : Market n) (t : Table) (v : ℕ)
    (indices : ∀ e : Event n, I.position e = I.ask e + 1)
    (valid : ∀ H ∈ (univ : Finset (Agent n)).powerset, check I t H)
    (value : (∑ H ∈ (univ : Finset (Agent n)).powerset, estimate t H) = v) :
    v ≤ I.states.card := by
  rw [← value]
  apply Market.family_lower
  intro H hH
  refine ⟨assignment (t (mask H)).1,digit (t (mask H)).2,?_,le_rfl⟩
  intro p r hp
  apply valid H hH p r
  unfold Market.Permitted at hp
  rw [indices] at hp
  exact hp

end StateMaximum
