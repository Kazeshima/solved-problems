import SemiBaxter.TraceEdges
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-!
The second pair in Beaton–Britt 6.1 already follows from Kasraoui's
Corollary 1.7(c). Here the involution acts on arbitrary words and
interchanges the two occurrence predicates at fixed values.
-/

noncomputable section
namespace SemiBaxter.Trace
open Classical

variable {a b c d : ℕ}

theorem flip_cross (hab : a < b) (hbc : b < c) (hcd : c < d) (v : Word) :
    factors a c b d (flip v) ↔ factors b d a c v := by
  have hac := lt_trans hab hbc
  have hbd := lt_trans hbc hcd
  have had := lt_trans hac hcd
  rw [factors_iff hac hbd hbc.ne', factors_iff hbd hac had.ne']
  exact reverse_overlap ⟨had,hbc⟩ v

theorem cross_flip (hab : a < b) (hbc : b < c) (hcd : c < d) (v : Word) :
    factors b d a c (flip v) ↔ factors a c b d v := by
  rw [← flip_cross hab hbc hcd, involution]

def contains13 (w : Word) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ factors a c b d w

def contains24 (w : Word) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ factors b d a c w

theorem flip_13 (v : Word) : contains13 (flip v) ↔ contains24 v := by
  constructor
  · rintro ⟨a,b,c,d,hab,hbc,hcd,h⟩
    exact ⟨a,b,c,d,hab,hbc,hcd,(flip_cross hab hbc hcd v).mp h⟩
  · rintro ⟨a,b,c,d,hab,hbc,hcd,h⟩
    exact ⟨a,b,c,d,hab,hbc,hcd,(flip_cross hab hbc hcd v).mpr h⟩

theorem flip_24 (v : Word) : contains24 (flip v) ↔ contains13 v := by
  rw [← flip_13, involution]

def avoiders13 (n : ℕ) : Finset Word :=
  ((List.range' 1 n).permutations.toFinset).filter (fun w => ¬ contains13 w)

def avoiders24 (n : ℕ) : Finset Word :=
  ((List.range' 1 n).permutations.toFinset).filter (fun w => ¬ contains24 w)

theorem mem13 {v : Word} {n : ℕ} :
    v ∈ avoiders13 n ↔ v.Perm (List.range' 1 n) ∧ ¬ contains13 v := by
  simp [avoiders13, List.mem_permutations]

theorem mem24 {v : Word} {n : ℕ} :
    v ∈ avoiders24 n ↔ v.Perm (List.range' 1 n) ∧ ¬ contains24 v := by
  simp [avoiders24, List.mem_permutations]

theorem conjecture_6_1_2 (n : ℕ) : (avoiders13 n).card = (avoiders24 n).card := by
  apply Finset.card_bij (fun v _ => flip v)
  · intro v hv
    obtain ⟨hp,ha⟩ := mem13.mp hv
    exact mem24.mpr ⟨(flip_perm v).trans hp,(flip_24 v).not.mpr ha⟩
  · intro v _ w _ h
    simpa only [involution] using congrArg flip h
  · intro v hv
    obtain ⟨hp,ha⟩ := mem24.mp hv
    exact ⟨flip v,mem13.mpr ⟨(flip_perm v).trans hp,(flip_13 v).not.mpr ha⟩,involution v⟩

end SemiBaxter.Trace
