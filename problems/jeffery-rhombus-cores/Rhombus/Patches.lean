import Rhombus.Words
import Rhombus.Action

/-!
# First coronas with all four ordered sector fillings

A patch includes the central rhombus, with one choice of edge tile in
each slot and one list of positive parts in each remaining sector. Reflections
reverse the lists and permute the sectors. The permutation of vertices differs
by one slot from that of the oriented edges.
-/

namespace Rhombus.Corona
open Finset DihedralGroup
noncomputable section

abbrev Fill := (List ℕ × List ℕ) × List ℕ × List ℕ
abbrev Patch := Σ _ : Quad, Fill

def fills (n k : ℕ) (p : Quad) : Finset Fill :=
  (words n (p.2.2+k-p.1.1) ×ˢ words n (p.1.1+(n-k)-p.1.2)) ×ˢ
  (words n (p.1.2+k-p.2.1) ×ˢ words n (p.2.1+(n-k)-p.2.2))

def patches (n k : ℕ) : Finset Patch := (cores n k).sigma (fills n k)

abbrev Configuration (n k : ℕ) := { z // z ∈ patches n k }

def shift (i : ℕ) (w : Fill) : Fill :=
  match i with
  | 0 => w
  | 1 => ((w.1.2,w.2.1),(w.2.2,w.1.1))
  | 2 => (w.2,w.1)
  | _ => ((w.2.2,w.1.1),(w.1.2,w.2.1))

def mirror (w : Fill) : Fill :=
  ((w.1.1.reverse,w.2.2.reverse),(w.2.1.reverse,w.1.2.reverse))

def move2 : DihedralGroup 2 → Fill → Fill
  | .r i => shift (2*i.val)
  | .sr i => fun w => mirror (shift (2*i.val) w)

def move4 : DihedralGroup 4 → Fill → Fill
  | .r i => shift i.val
  | .sr i => fun w => mirror (shift i.val w)

private theorem mirror_mem (n k : ℕ) {p : Quad} (hp : p ∈ cores n k)
    {w : Fill} (hw : w ∈ fills n k p) : mirror w ∈ fills n k (rev n p) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mem_cores] at hp
  simp only [mirror,rev,fills,mem_product,reverse_words] at hw ⊢
  rw [show n-a+k-(n-d) = d+k-a by omega,
      show n-d+(n-k)-(n-c) = c+(n-k)-d by omega,
      show n-c+k-(n-b) = b+k-c by omega,
      show n-b+(n-k)-(n-a) = a+(n-k)-b by omega]
  exact ⟨⟨hw.1.1,hw.2.2⟩,hw.2.1,hw.1.2⟩

private theorem turn2_mem (n k : ℕ) {p : Quad}
    {w : Fill} (hw : w ∈ fills n k p) (i : ZMod 2) :
    shift (2*i.val) w ∈ fills n k (spin (2*i.val) p) := by
  fin_cases i
  · exact hw
  · change shift 2 w ∈ fills n k (spin 2 p)
    simp only [fills,spin,shift,mem_product] at hw ⊢
    exact ⟨hw.2,hw.1⟩

private theorem turn4_mem (k : ℕ) {p : Quad}
    {w : Fill} (hw : w ∈ fills (2*k) k p) (i : ZMod 4) :
    shift i.val w ∈ fills (2*k) k (spin i.val p) := by
  fin_cases i
  · exact hw
  · change shift 1 w ∈ fills (2*k) k (spin 1 p)
    simp only [fills,spin,shift,mem_product,show 2*k-k = k by omega] at hw ⊢
    exact ⟨⟨hw.1.2,hw.2.1⟩,hw.2.2,hw.1.1⟩
  · exact turn2_mem _ _ hw 1
  · change shift 3 w ∈ fills (2*k) k (spin 3 p)
    simp only [fills,spin,shift,mem_product,show 2*k-k = k by omega] at hw ⊢
    exact ⟨⟨hw.2.2,hw.1.1⟩,hw.1.2,hw.2.1⟩

private def revTwice (w : Fill) : Fill :=
  ((w.1.1.reverse.reverse,w.1.2.reverse.reverse),(w.2.1.reverse.reverse,w.2.2.reverse.reverse))

private theorem revTwice_eq (w : Fill) : revTwice w = w := by simp [revTwice]

private theorem move2_mul (g h : DihedralGroup 2) (w : Fill) :
    move2 (g*h) w = move2 g (move2 h w) := by
  rcases g with i|i <;> rcases h with j|j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · refine Eq.trans (congrArg (shift (2 * (j-i).val)) (revTwice_eq w).symm) ?_
    fin_cases i <;> fin_cases j <;> rfl

private theorem move4_mul (g h : DihedralGroup 4) (w : Fill) :
    move4 (g*h) w = move4 g (move4 h w) := by
  rcases g with i|i <;> rcases h with j|j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · refine Eq.trans (congrArg (shift (j-i).val) (revTwice_eq w).symm) ?_
    fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 600000 in
private theorem patch2_mem (n k : ℕ) (g : DihedralGroup 2) {z : Patch}
    (h : z ∈ patches n k) :
    (⟨smallMap n g z.1,move2 g z.2⟩ : Patch) ∈ patches n k := by
  have ⟨hp, hw⟩ := mem_sigma.mp h
  have hh (g : DihedralGroup 2) : smallMap n g z.1 ∈ cores n k :=
    (g • (⟨z.1,hp⟩ : Core n k)).property
  refine mem_sigma.mpr ⟨hh g,?_⟩
  cases g with
  | r i => exact turn2_mem n k (p := z.1) (w := z.2) hw i
  | sr i =>
    have hspin : spin (2*i.val) z.1 ∈ cores n k := by simpa only [smallMap] using hh (r i)
    simp only [move2,smallMap]
    have hshift := turn2_mem n k (p := z.1) (w := z.2) hw i
    exact mirror_mem n k (p := spin (2*i.val) z.1) (w := shift (2*i.val) z.2) hspin hshift

set_option maxHeartbeats 600000 in
private theorem patch4_mem (k : ℕ) (g : DihedralGroup 4) {z : Patch}
    (h : z ∈ patches (2*k) k) :
    (⟨squareMap (2*k) g z.1,move4 g z.2⟩ : Patch) ∈ patches (2*k) k := by
  have ⟨hp, hw⟩ := mem_sigma.mp h
  have hh (g : DihedralGroup 4) : squareMap (2*k) g z.1 ∈ cores (2*k) k :=
    (g • (⟨z.1,hp⟩ : Core (2*k) k)).property
  refine mem_sigma.mpr ⟨hh g,?_⟩
  cases g with
  | r i => exact turn4_mem k (p := z.1) (w := z.2) hw i
  | sr i =>
    have hspin : spin i.val z.1 ∈ cores (2*k) k := by simpa only [squareMap] using hh (r i)
    simp only [move4,squareMap]
    have hshift := turn4_mem k (p := z.1) (w := z.2) hw i
    exact mirror_mem (2*k) k (p := spin i.val z.1) (w := shift i.val z.2) hspin hshift

instance patchSmall (n k : ℕ) : MulAction (DihedralGroup 2) (Configuration n k) where
  smul g z := ⟨⟨smallMap n g z.val.1,move2 g z.val.2⟩,patch2_mem n k g z.property⟩
  one_smul _ := rfl
  mul_smul := by
    rintro g h ⟨⟨p,w⟩,hz⟩
    apply Subtype.ext
    have hc : smallMap n (g*h) p = smallMap n g (smallMap n h p) :=
      congrArg Subtype.val (mul_smul g h (⟨p,(mem_sigma.mp hz).1⟩ : Core n k))
    exact congrArg₂ (fun p w => (⟨p,w⟩ : Patch)) hc (move2_mul g h w)

instance patchSquare (k : ℕ) : MulAction (DihedralGroup 4) (Configuration (2*k) k) where
  smul g z := ⟨⟨squareMap (2*k) g z.val.1,move4 g z.val.2⟩,patch4_mem k g z.property⟩
  one_smul _ := rfl
  mul_smul := by
    rintro g h ⟨⟨p,w⟩,hz⟩
    apply Subtype.ext
    have hc : squareMap (2*k) (g*h) p = squareMap (2*k) g (squareMap (2*k) h p) :=
      congrArg Subtype.val (mul_smul g h (⟨p,(mem_sigma.mp hz).1⟩ : Core (2*k) k))
    exact congrArg₂ (fun p w => (⟨p,w⟩ : Patch)) hc (move4_mul g h w)

def smallOrbits (n k : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (DihedralGroup 2) (Configuration n k)))

def squareOrbits (k : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (DihedralGroup 4) (Configuration (2*k) k)))

/-- First coronas with rotations and reflections identified in Jeffery's model. -/
def orbits (n k : ℕ) : ℕ :=
  if n = 2*k then squareOrbits k else smallOrbits n k

/-- The first-corona coefficient sum counts the actual decorated objects. -/
theorem patch_count (n k : ℕ) (hn : 2 ≤ n) :
    ((patches n k).card : ℚ) = total n k := by
  simp only [patches,card_sigma,fills,card_product,Nat.cast_sum,Nat.cast_mul,card_words _ _ hn,
    total,mul_assoc]

end
end Rhombus.Corona
