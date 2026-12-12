import ConvexGrowth.Addresses
import ConvexGrowth.Supremum
import ConvexGrowth.Budget

/-! Formulate the remaining combinatorial input using the two
recovery maps, with explicit sparse positional records. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology

def StackMaps (A : Block → Prop) (k : ℕ) :=
  ∀ a, A a → 0 < a.period ∧ ∃ P : ℕ,
    ∀ b : ℕ, 0 < b → ∀ n : ℕ, P + a.period*(2*b) ≤ n →
      ∃ make : (Fin (2*b) → Fin a.choices) → ↥(LocalConvex.permutations k n),
      ∃ read : ↥(LocalConvex.permutations k n) → Option (Fin (2*b) → Fin a.choices),
      ∀ p, read (make p) = some p

def SparseMaps (A : Block → Prop) (k : ℕ) :=
  ∃ C M₀ : ℕ, 0 < C ∧ ∀ M ≥ M₀, ∀ r : ℕ, 0 < r →
    ∀ᶠ n : ℕ in atTop, ∃ (N d b : ℕ) (ls : List (List Block)),
      N ≤ C*n ∧ M*d ≤ C*n ∧ b*(2*r) ≤ n ∧ ls.length ≤ N.choose d * 2^b ∧
      (∀ L ∈ ls, Fits A r n L) ∧
      ∃ enc : ↥(LocalConvex.permutations k n) → Address ls,
      ∃ dec : Address ls → List ℕ, ∀ p, dec (enc p) = p.val

variable {A : Block → Prop} {k : ℕ}

theorem stack_of_maps (hs : StackMaps A k) : Stacks A k := by
  intro a ha
  obtain ⟨hp,_,hh⟩ := hs a ha
  exact repeatable_of_recovery hp hh

theorem codes_of_maps (hc : SparseMaps A k) : CodeLaw A k := by
  obtain ⟨C,M₀,hC,h⟩ := hc
  intro r hr
  let M := max M₀ (precisionScale C r)
  filter_upwards [h M (le_max_left _ _) r hr] with n hn
  obtain ⟨N,d,b,ls,hN,hd,hb,hl,hf,enc,dec,hinv⟩ := hn
  exact finiteCode_of_recovery ls
    (record_budget hC (le_max_right _ _) hN hd hb hl) hf enc dec hinv

theorem maps_imply_growth (hk : k ≥ 3) (hs : StackMaps A k) (hc : SparseMaps A k) :
    Tendsto (rootCount k) atTop (𝓝 (rate k)) ∧
    IsLUB (familyRoot '' {a | A a}) (rate k) := by
  have hs' := stack_of_maps hs
  have hc' := codes_of_maps hc
  exact ⟨code_implies_growth hk hs' hc',code_implies_supremum hk hs' hc'⟩

end ConvexGrowth
